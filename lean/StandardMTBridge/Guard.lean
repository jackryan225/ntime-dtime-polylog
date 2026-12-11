import StandardMTBridge.PaperSys

/-!
# Hardwiring the inputs of length `0` and `1` on a textbook machine

The two models use different guess budgets on the inputs of length `0` and `1` (the manuscript reads `log n` as
`log max(n, 2)` in guess budgets). The class theorems therefore hardwire the three answers on these inputs.

`guard D tab` first looks at the cells `1` and `2` of tape `0`:

* cell `1` blank (`x = []`): halt with the answer `tab []` (2 steps);
* cell `2` blank (`x = [b]`): halt with the answer `tab [b]` (3 steps);
* otherwise step back to the endmarker and run `D` (4 extra steps).

Nothing is written and the other tapes are not touched, so the guess plays no role on the short inputs.
-/

namespace StandardMTBridge
namespace Paper

open Sys

/-- The states of the guard. -/
inductive GS
  | s0
  | s1
  | s2 (b : Bool)
  | s3
  | fin (b : Bool)
  deriving DecidableEq

instance : Fintype GS :=
  ⟨{.s0, .s1, .s2 false, .s2 true, .s3, .fin false, .fin true}, fun x => by
    cases x with
    | s2 b => cases b <;> simp
    | fin b => cases b <;> simp
    | _ => simp⟩

section

variable (D : DTM) (tab : List Bool → Bool)

open Classical in
/-- The transition function of the guarded machine. -/
noncomputable def guardδ : GS ⊕ D.Q → (Fin (D.k + 1) → D.Γ) →
    Option ((GS ⊕ D.Q) × (Fin (D.k + 1) → D.Γ) × (Fin (D.k + 1) → Move))
  | Sum.inl .s0, s => some (Sum.inl .s1, s, fun i => if i = 0 then Move.right else Move.stay)
  | Sum.inl .s1, s =>
    if s 0 = D.blank then some (Sum.inl (.fin (tab [])), s, fun _ => Move.stay)
    else if s 0 = D.bit true then
      some (Sum.inl (.s2 true), s, fun i => if i = 0 then Move.right else Move.stay)
    else some (Sum.inl (.s2 false), s, fun i => if i = 0 then Move.right else Move.stay)
  | Sum.inl (.s2 b), s =>
    if s 0 = D.blank then some (Sum.inl (.fin (tab [b])), s, fun _ => Move.stay)
    else if s 0 = D.marker then none
    else some (Sum.inl .s3, s, fun i => if i = 0 then Move.left else Move.stay)
  | Sum.inl .s3, s =>
    if s 0 = D.marker then none
    else some (Sum.inr D.start, s, fun i => if i = 0 then Move.left else Move.stay)
  | Sum.inl (.fin _), _ => none
  | Sum.inr q, s => (D.δ q s).map fun o => (Sum.inr o.1, o.2.1, o.2.2)

/-- `D` with the answers on the inputs of length `0` and `1` replaced by `tab`. -/
noncomputable def guard : DTM where
  k := D.k
  Γ := D.Γ
  blank := D.blank
  marker := D.marker
  bit := D.bit
  bit_injective := D.bit_injective
  bit_ne_blank := D.bit_ne_blank
  bit_ne_marker := D.bit_ne_marker
  marker_ne_blank := D.marker_ne_blank
  Q := GS ⊕ D.Q
  start := Sum.inl .s0
  δ := guardδ D tab
  accept := fun q =>
    match q with
    | Sum.inl (.fin b) => b
    | Sum.inl _ => false
    | Sum.inr q => D.accept q
  legal := by
    intro q s o ho i
    have key : ∀ (q' : GS ⊕ D.Q) (m : Fin (D.k + 1) → Move), some (q', s, m) = some o →
        (s i = D.marker → m i ≠ Move.left) →
        (o.2.1 i = D.marker ↔ s i = D.marker) ∧ (s i = D.marker → o.2.2 i ≠ Move.left) := by
      intro q' m h hm
      obtain rfl := Option.some.inj h
      exact ⟨Iff.rfl, hm⟩
    have hright : ∀ j : Fin (D.k + 1), (if j = 0 then Move.right else Move.stay) ≠ Move.left := by
      intro j
      split_ifs <;> exact fun h => by cases h
    have hleft : s 0 ≠ D.marker → s i = D.marker → (if i = 0 then Move.left else Move.stay) ≠ Move.left := by
      intro h0 hs
      by_cases hi : i = 0
      · subst hi
        exact absurd hs h0
      · simp only [hi, ↓reduceIte]
        exact fun h => by cases h
    rcases q with (_ | _ | b | _ | b) | q
    · exact key _ _ ho (fun _ => hright i)
    · simp only [guardδ] at ho
      split_ifs at ho
      · exact key _ _ ho (fun _ h => by cases h)
      · exact key _ _ ho (fun _ => hright i)
      · exact key _ _ ho (fun _ => hright i)
    · simp only [guardδ] at ho
      split_ifs at ho with h1 h2
      · exact key _ _ ho (fun _ h => by cases h)
      · exact key _ _ ho (hleft h2)
    · simp only [guardδ] at ho
      split_ifs at ho with h2
      exact key _ _ ho (hleft h2)
    · cases ho
    · have ho' : (D.δ q s).map (fun o => ((Sum.inr o.1 : GS ⊕ D.Q), o.2.1, o.2.2)) = some o := ho
      obtain ⟨o', ho'', rfl⟩ := Option.map_eq_some_iff.1 ho'
      exact D.legal q s o' ho'' i

/-- The configurations of the guarded machine. -/
abbrev GConf : Type := Cfg D.k D.Γ (GS ⊕ D.Q) D.blank

variable {D}

/-- A configuration of `D` as a configuration of the guarded machine. -/
def gemb (c : D.toNTM.Conf) : GConf D := ⟨Sum.inr c.q, c.head, c.tape, c.finite⟩

theorem gemb_reach : ∀ (t : ℕ) (c c' : D.toNTM.Conf), (psys D.toNTM).Reach c t c' →
    (psys (guard D tab).toNTM).Reach (gemb c) t (gemb c')
  | 0, c, c', h => by
    obtain rfl := reach_zero.1 h
    exact Reach.refl _
  | t + 1, c, c', h => by
    obtain ⟨o, ho, hr⟩ := reach_succ.1 h
    have ho' : D.δ c.q c.scan = some o := by
      have : o ∈ (D.δ c.q c.scan).toList := ho
      cases hδ : D.δ c.q c.scan with
      | none => rw [hδ] at this; cases this
      | some o' => rw [hδ] at this; exact congrArg some (List.mem_singleton.1 this).symm
    refine reach_succ.2 ⟨(Sum.inr o.1, o.2.1, o.2.2), ?_, gemb_reach t _ c' hr⟩
    show _ ∈ ((D.δ c.q c.scan).map fun o => ((Sum.inr o.1 : GS ⊕ D.Q), o.2.1, o.2.2)).toList
    rw [ho']
    exact List.mem_singleton.2 rfl

theorem gemb_halted (c : D.toNTM.Conf) (h : (psys D.toNTM).Halted c) :
    (psys (guard D tab).toNTM).Halted (gemb c) := by
  have h' : (D.δ c.q c.scan).toList = [] := (psys_halted D.toNTM c).1 h
  refine (psys_halted (guard D tab).toNTM (gemb c)).2 ?_
  show ((D.δ c.q c.scan).map fun o => ((Sum.inr o.1 : GS ⊕ D.Q), o.2.1, o.2.2)).toList = []
  cases hδ : D.δ c.q c.scan with
  | none => rfl
  | some o =>
    rw [hδ] at h'
    cases h'

/-- One step of the guarded machine. -/
theorem guard_step {c : GConf D}
    {o : (GS ⊕ D.Q) × (Fin (D.k + 1) → D.Γ) × (Fin (D.k + 1) → Move)}
    (h : guardδ D tab c.q c.scan = some o) : (psys (guard D tab).toNTM).Reach c 1 (c.apply o) :=
  Reach.step (A := psys (guard D tab).toNTM) (by
    show o ∈ (guardδ D tab c.q c.scan).toList
    rw [h]
    exact List.mem_singleton.2 rfl)

/-- The configurations of the guard phase: the initial tapes, the head of tape `0` on cell `h`, the others on
cell `0`. -/
def gcfg (inp : Fin (D.k + 1) → List Bool) (q : GS ⊕ D.Q) (h : ℕ) : GConf D where
  q := q
  head := fun i => if i = 0 then h else 0
  tape := fun i => inputTape D.marker D.blank D.bit (inp i)
  finite := fun i => inputTape_finite D.marker D.blank D.bit (inp i)

theorem gcfg_init (inp : Fin (D.k + 1) → List Bool) :
    (guard D tab).toNTM.initWith inp = gcfg inp (Sum.inl GS.s0) 0 :=
  Cfg.ext' rfl (funext fun i => by show (0 : ℕ) = if i = 0 then 0 else 0; split_ifs <;> rfl) rfl

theorem gcfg_emb (inp : Fin (D.k + 1) → List Bool) :
    gemb (D.toNTM.initWith inp) = gcfg inp (Sum.inr D.start) 0 :=
  Cfg.ext' rfl (funext fun i => by show (0 : ℕ) = if i = 0 then 0 else 0; split_ifs <;> rfl) rfl

theorem gcfg_scan (inp : Fin (D.k + 1) → List Bool) (q : GS ⊕ D.Q) (h : ℕ) :
    (gcfg inp q h).scan 0 = inputTape D.marker D.blank D.bit (inp 0) h := by
  show inputTape D.marker D.blank D.bit (inp 0) (if (0 : Fin (D.k + 1)) = 0 then h else 0) = _
  simp only [↓reduceIte]

theorem gcfg_apply (inp : Fin (D.k + 1) → List Bool) (q q' : GS ⊕ D.Q) (h : ℕ) (mv : Fin (D.k + 1) → Move)
    (hmv : ∀ i, i ≠ 0 → mv i = Move.stay) :
    (gcfg inp q h).apply (q', (gcfg inp q h).scan, mv) = gcfg inp q' ((mv 0).apply h) := by
  refine Cfg.ext' rfl (funext fun i => ?_) (funext fun i => ?_)
  · show (mv i).apply (if i = 0 then h else 0) = if i = 0 then (mv 0).apply h else 0
    by_cases hi : i = 0
    · subst hi
      simp
    · simp only [hi, ↓reduceIte, hmv i hi]
      rfl
  · exact Function.update_eq_self _ _

/-- A step of the guard phase. -/
theorem gcfg_step (inp : Fin (D.k + 1) → List Bool) (q q' : GS ⊕ D.Q) (h : ℕ) (mv : Fin (D.k + 1) → Move)
    (hmv : ∀ i, i ≠ 0 → mv i = Move.stay)
    (hδ : guardδ D tab q (gcfg inp q h).scan = some (q', (gcfg inp q h).scan, mv)) :
    (psys (guard D tab).toNTM).Reach (gcfg inp q h) 1 (gcfg inp q' ((mv 0).apply h)) := by
  exact (congrArg (fun z : GConf D => (psys (guard D tab).toNTM).Reach (gcfg inp q h) 1 z)
    (gcfg_apply inp q q' h mv hmv)).mp (guard_step tab (c := gcfg inp q h) hδ)

theorem stay_of_ne {m : Move} (i : Fin (D.k + 1)) (hi : i ≠ 0) :
    (if i = 0 then m else Move.stay) = Move.stay := by
  simp only [hi, ↓reduceIte]

theorem bit_false_ne_true : D.bit false ≠ D.bit true := fun h => absurd (D.bit_injective h) (by decide)

/-- The first step. -/
theorem guard_first (inp : Fin (D.k + 1) → List Bool) :
    (psys (guard D tab).toNTM).Reach ((guard D tab).toNTM.initWith inp) 1 (gcfg inp (Sum.inl GS.s1) 1) := by
  rw [gcfg_init]
  exact gcfg_step tab inp (Sum.inl GS.s0) (Sum.inl GS.s1) 0 (fun i => if i = 0 then Move.right else Move.stay)
    (fun i hi => stay_of_ne i hi) rfl

/-- On an input of length at least `2` the guard takes four steps and starts `D`. -/
theorem guard_long (inp : Fin (D.k + 1) → List Bool) {b₀ b₁ : Bool} {rest : List Bool}
    (hx : inp 0 = b₀ :: b₁ :: rest) :
    (psys (guard D tab).toNTM).Reach ((guard D tab).toNTM.initWith inp) 4 (gemb (D.toNTM.initWith inp)) := by
  have hs1 : (gcfg inp (Sum.inl GS.s1) 1).scan 0 = D.bit b₀ := by rw [gcfg_scan, hx]; rfl
  have h1 : (psys (guard D tab).toNTM).Reach (gcfg inp (Sum.inl GS.s1) 1) 1
      (gcfg inp (Sum.inl (GS.s2 b₀)) 2) := by
    refine gcfg_step tab inp (Sum.inl GS.s1) (Sum.inl (GS.s2 b₀)) 1
      (fun i => if i = 0 then Move.right else Move.stay) (fun i hi => stay_of_ne i hi) ?_
    cases b₀ <;> simp only [guardδ, hs1, D.bit_ne_blank, bit_false_ne_true, ↓reduceIte]
  have hs2 : (gcfg inp (Sum.inl (GS.s2 b₀)) 2).scan 0 = D.bit b₁ := by rw [gcfg_scan, hx]; rfl
  have h2 : (psys (guard D tab).toNTM).Reach (gcfg inp (Sum.inl (GS.s2 b₀)) 2) 1
      (gcfg inp (Sum.inl GS.s3) 1) := by
    refine gcfg_step tab inp (Sum.inl (GS.s2 b₀)) (Sum.inl GS.s3) 2
      (fun i => if i = 0 then Move.left else Move.stay) (fun i hi => stay_of_ne i hi) ?_
    simp only [guardδ, hs2, D.bit_ne_blank b₁, D.bit_ne_marker b₁, ↓reduceIte]
  have hs3 : (gcfg inp (Sum.inl GS.s3) 1).scan 0 = D.bit b₀ := by rw [gcfg_scan, hx]; rfl
  have h3 : (psys (guard D tab).toNTM).Reach (gcfg inp (Sum.inl GS.s3) 1) 1
      (gcfg inp (Sum.inr D.start) 0) := by
    refine gcfg_step tab inp (Sum.inl GS.s3) (Sum.inr D.start) 1
      (fun i => if i = 0 then Move.left else Move.stay) (fun i hi => stay_of_ne i hi) ?_
    simp only [guardδ, hs3, D.bit_ne_marker b₀, ↓reduceIte]
  rw [gcfg_emb]
  exact (((guard_first tab inp).trans h1).trans h2).trans h3

theorem guard_fin_halted (inp : Fin (D.k + 1) → List Bool) (b : Bool) (h : ℕ) :
    (psys (guard D tab).toNTM).Halted (gcfg inp (Sum.inl (GS.fin b)) h) :=
  (psys_halted (guard D tab).toNTM _).2 rfl

/-- On the empty input the guard halts with the answer `tab []`. -/
theorem guard_nil (inp : Fin (D.k + 1) → List Bool) (hx : inp 0 = []) :
    ∃ c : GConf D, (psys (guard D tab).toNTM).Reach ((guard D tab).toNTM.initWith inp) 2 c ∧
      (psys (guard D tab).toNTM).Halted c ∧ (guard D tab).accept c.q = tab [] := by
  have hs1 : (gcfg inp (Sum.inl GS.s1) 1).scan 0 = D.blank := by rw [gcfg_scan, hx]; rfl
  have h1 : (psys (guard D tab).toNTM).Reach (gcfg inp (Sum.inl GS.s1) 1) 1
      (gcfg inp (Sum.inl (GS.fin (tab []))) 1) := by
    refine gcfg_step tab inp (Sum.inl GS.s1) (Sum.inl (GS.fin (tab []))) 1 (fun _ => Move.stay)
      (fun _ _ => rfl) ?_
    simp only [guardδ, hs1, ↓reduceIte]
  exact ⟨_, (guard_first tab inp).trans h1, guard_fin_halted tab inp _ _, rfl⟩

/-- On a one-letter input the guard halts with the answer `tab [b]`. -/
theorem guard_one (inp : Fin (D.k + 1) → List Bool) {b : Bool} (hx : inp 0 = [b]) :
    ∃ c : GConf D, (psys (guard D tab).toNTM).Reach ((guard D tab).toNTM.initWith inp) 3 c ∧
      (psys (guard D tab).toNTM).Halted c ∧ (guard D tab).accept c.q = tab [b] := by
  have hs1 : (gcfg inp (Sum.inl GS.s1) 1).scan 0 = D.bit b := by rw [gcfg_scan, hx]; rfl
  have h1 : (psys (guard D tab).toNTM).Reach (gcfg inp (Sum.inl GS.s1) 1) 1
      (gcfg inp (Sum.inl (GS.s2 b)) 2) := by
    refine gcfg_step tab inp (Sum.inl GS.s1) (Sum.inl (GS.s2 b)) 1
      (fun i => if i = 0 then Move.right else Move.stay) (fun i hi => stay_of_ne i hi) ?_
    cases b <;> simp only [guardδ, hs1, D.bit_ne_blank, bit_false_ne_true, ↓reduceIte]
  have hs2 : (gcfg inp (Sum.inl (GS.s2 b)) 2).scan 0 = D.blank := by rw [gcfg_scan, hx]; rfl
  have h2 : (psys (guard D tab).toNTM).Reach (gcfg inp (Sum.inl (GS.s2 b)) 2) 1
      (gcfg inp (Sum.inl (GS.fin (tab [b]))) 2) := by
    refine gcfg_step tab inp (Sum.inl (GS.s2 b)) (Sum.inl (GS.fin (tab [b]))) 2 (fun _ => Move.stay)
      (fun _ _ => rfl) ?_
    simp only [guardδ, hs2, ↓reduceIte]
  exact ⟨_, ((guard_first tab inp).trans h1).trans h2, guard_fin_halted tab inp _ _, rfl⟩

end

/-! ## Verifiers -/

/-- The guarded verifier. -/
noncomputable def guardV (P : Verifier) (tab : List Bool → Bool) : Verifier where
  toDTM := guard P.toDTM tab
  two_tapes := P.two_tapes

/-- On inputs of length at least `2` the guarded verifier answers as the verifier, four steps later. -/
theorem guardV_long (P : Verifier) (tab : List Bool → Bool) {x w : List Bool} {b : Bool} {T : ℕ}
    (hx : 2 ≤ x.length) (h : PairHaltsWithin P x w b T) : PairHaltsWithin (guardV P tab) x w b (T + 4) := by
  obtain ⟨t, ht, c, hc, hh, hb⟩ := (pairHaltsWithin_iff P x w b T).1 h
  obtain ⟨b₀, b₁, rest, rfl⟩ : ∃ b₀ b₁ rest, x = b₀ :: b₁ :: rest := by
    match x, hx with
    | b₀ :: b₁ :: rest, _ => exact ⟨b₀, b₁, rest, rfl⟩
  refine (pairHaltsWithin_iff (guardV P tab) _ w b (T + 4)).2
    ⟨4 + t, by omega, gemb c, ?_, gemb_halted tab c hh, hb⟩
  exact (guard_long tab (D := P.toDTM) (b₀ := b₀) (b₁ := b₁) (rest := rest)
    (fun i : Fin (P.k + 1) => if i = 0 then b₀ :: b₁ :: rest else if (i : ℕ) = 1 then w else [])
    (by simp)).trans (gemb_reach tab t _ c hc)

/-- On inputs of length at most `1` the guarded verifier answers `tab x` within three steps, whatever the guess. -/
theorem guardV_short (P : Verifier) (tab : List Bool → Bool) {x : List Bool} (w : List Bool)
    (hx : x.length ≤ 1) : PairHaltsWithin (guardV P tab) x w (tab x) 3 := by
  match x, hx with
  | [], _ =>
    obtain ⟨c, hc, hh, hb⟩ := guard_nil tab (D := P.toDTM)
      (fun i : Fin (P.k + 1) => if i = 0 then [] else if (i : ℕ) = 1 then w else []) (by simp)
    exact (pairHaltsWithin_iff (guardV P tab) [] w (tab []) 3).2 ⟨2, by omega, c, hc, hh, hb⟩
  | [b], _ =>
    obtain ⟨c, hc, hh, hb⟩ := guard_one tab (D := P.toDTM) (b := b)
      (fun i : Fin (P.k + 1) => if i = 0 then [b] else if (i : ℕ) = 1 then w else []) (by simp)
    exact (pairHaltsWithin_iff (guardV P tab) [b] w (tab [b]) 3).2 ⟨3, le_rfl, c, hc, hh, hb⟩

end Paper
end StandardMTBridge
