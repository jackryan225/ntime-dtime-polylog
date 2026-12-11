import StandardMTBridge.PaperSys
import StandardMTBridge.LeanSys

/-!
# Compiler: two-way `C1Challenge` machine → textbook one-way endmarked machine (two-track folding)

A two-way tape is folded at the origin: physical cell `1 + i` of the one-way tape holds the pair of the symbols at the
logical coordinates `i` and `-1 - i`, together with a mark that is set exactly on physical cell `1`. For every
simulated tape the finite control keeps one side bit (`false`: the head is on the track of the coordinates `≥ 0`).
A logical move is one physical move: on the negative track the direction is reversed, and at the fold (`0 ↔ -1`,
recognised by the mark) the physical head stays and the side bit flips. Each write changes one track of the scanned
cell and preserves the other one. No address counter is kept.

`l2p V k ι Boot b₀ boot` simulates tape `κ` of `V` on the one-way tape `ι κ`; one-way tapes outside the range of `ι`
are left alone by the simulation. The states `Boot` carry a deterministic set-up program that is run first.
All transitions go through `wrap`, which makes the syntactic endmarker convention hold by construction.

`l2pBisim`: the simulation is step for step and transition values correspond one to one.
-/

namespace StandardMTBridge

open C1Challenge Turing

/-- A cell of a folded tape: the symbols at the coordinates `i` and `-1 - i`, and the mark of the first cell. -/
abbrev FCell (Γ : Type) : Type := Γ × Γ × Bool

section Fold

variable {Γ : Type} [Inhabited Γ]

/-- The symbol on the active track (`default` on the endmarker). -/
def rd (neg : Bool) : Option (FCell Γ) → Γ
  | none => default
  | some x => if neg then x.2.1 else x.1

/-- Write on the active track. -/
def wr (neg : Bool) (w : Γ) (x : FCell Γ) : FCell Γ := if neg then (x.1, w, x.2.2) else (w, x.2.1, x.2.2)

/-- The mark of a cell. -/
def cmark : Option (FCell Γ) → Bool
  | none => false
  | some x => x.2.2

omit [Inhabited Γ] in
theorem wr_injective (neg : Bool) (x : FCell Γ) : Function.Injective fun w => wr neg w x := by
  intro a b h
  cases neg
  · exact congrArg Prod.fst h
  · exact congrArg (fun y : FCell Γ => y.2.1) h

/-- The physical move and the new side bit, from the side bit, the mark of the scanned cell and the logical move. -/
def phys : Bool → Bool → HeadMove → Paper.Move × Bool
  | false, true, .left => (.stay, true)
  | false, false, .left => (.left, false)
  | false, _, .stay => (.stay, false)
  | false, _, .right => (.right, false)
  | true, _, .left => (.right, true)
  | true, _, .stay => (.stay, true)
  | true, true, .right => (.stay, false)
  | true, false, .right => (.left, true)

theorem phys_injective (neg mk : Bool) : Function.Injective (phys neg mk) := by
  intro a b h
  cases neg <;> cases mk <;> cases a <;> cases b <;> first | rfl | (simp [phys] at h)

/-- The logical coordinate of the head, from the side bit and the physical cell. -/
def fpos (neg : Bool) (h : ℕ) : ℤ := if neg then -(h : ℤ) else (h : ℤ) - 1

/-- `FR T neg h tp`: the one-way tape `tp`, with its head on cell `h ≥ 1` and side bit `neg`, is the folding of the
two-way tape `T`. -/
def FR (T : Tape Γ) (neg : Bool) (h : ℕ) (tp : ℕ → Option (FCell Γ)) : Prop :=
  1 ≤ h ∧ ∀ j : ℕ, tp (j + 1) =
    some (T.nth ((j : ℤ) - fpos neg h), T.nth (-1 - (j : ℤ) - fpos neg h), decide (j = 0))

theorem FR.scan_some {T : Tape Γ} {neg : Bool} {h : ℕ} {tp : ℕ → Option (FCell Γ)} (hF : FR T neg h tp) :
    ∃ x, tp h = some x := by
  obtain ⟨hh, hj⟩ := hF
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  exact ⟨_, hj j⟩

theorem FR.rd_eq {T : Tape Γ} {neg : Bool} {h : ℕ} {tp : ℕ → Option (FCell Γ)} (hF : FR T neg h tp) :
    rd neg (tp h) = T.head := by
  obtain ⟨hh, hj⟩ := hF
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  rw [hj j]
  cases neg
  · have h0 : (j : ℤ) - fpos false (j + 1) = 0 := by simp [fpos]
    simp only [rd, h0, Bool.false_eq_true, ↓reduceIte]
    rfl
  · have h0 : -1 - (j : ℤ) - fpos true (j + 1) = 0 := by simp [fpos]; ring
    simp only [rd, h0, ↓reduceIte]
    rfl

/-- One simulated step on one tape. -/
theorem FR.step {T : Tape Γ} {neg : Bool} {h : ℕ} {tp : ℕ → Option (FCell Γ)} (hF : FR T neg h tp)
    (w : Γ) (m : HeadMove) :
    FR (m.apply (T.write w)) (phys neg (cmark (tp h)) m).2 ((phys neg (cmark (tp h)) m).1.apply h)
      (Function.update tp h ((tp h).map (wr neg w))) := by
  obtain ⟨hh, hj⟩ := hF
  obtain ⟨j₀, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  have hmk : cmark (tp (j₀ + 1)) = decide (j₀ = 0) := by rw [hj j₀]; rfl
  rw [hmk]
  have hp : 1 ≤ (phys neg (decide (j₀ = 0)) m).1.apply (j₀ + 1) ∧
      fpos (phys neg (decide (j₀ = 0)) m).2 ((phys neg (decide (j₀ = 0)) m).1.apply (j₀ + 1)) =
        fpos neg (j₀ + 1) + HeadMove.shift m := by
    by_cases h0 : j₀ = 0
    · subst h0
      cases neg <;> cases m <;> simp [phys, fpos, HeadMove.shift, Paper.Move.apply]
    · have hd : decide (j₀ = 0) = false := by simp [h0]
      rw [hd]
      cases neg <;> cases m <;> simp [phys, fpos, HeadMove.shift, Paper.Move.apply] <;> omega
  refine ⟨hp.1, fun j => ?_⟩
  rw [nth_apply_write, nth_apply_write, hp.2]
  have e1 : (j : ℤ) - (fpos neg (j₀ + 1) + HeadMove.shift m) + HeadMove.shift m =
      (j : ℤ) - fpos neg (j₀ + 1) := by ring
  have e2 : -1 - (j : ℤ) - (fpos neg (j₀ + 1) + HeadMove.shift m) + HeadMove.shift m =
      -1 - (j : ℤ) - fpos neg (j₀ + 1) := by ring
  rw [e1, e2]
  by_cases hjj : j = j₀
  · subst hjj
    rw [Function.update_self, hj j, Option.map_some]
    cases neg
    · have a1 : (j : ℤ) - fpos false (j + 1) = 0 := by simp [fpos]
      have a2 : ¬ (-1 - (j : ℤ) - fpos false (j + 1) = 0) := by simp [fpos]; omega
      simp only [a1, a2, ↓reduceIte, wr, Bool.false_eq_true]
    · have a1 : ¬ ((j : ℤ) - fpos true (j + 1) = 0) := by simp [fpos]; omega
      have a2 : -1 - (j : ℤ) - fpos true (j + 1) = 0 := by simp [fpos]; ring
      simp only [a1, a2, ↓reduceIte, wr]
  · rw [Function.update_of_ne (by omega), hj j]
    cases neg
    · have a1 : ¬ ((j : ℤ) - fpos false (j₀ + 1) = 0) := by simp [fpos]; omega
      have a2 : ¬ (-1 - (j : ℤ) - fpos false (j₀ + 1) = 0) := by simp [fpos]; omega
      simp only [a1, a2, ↓reduceIte]
    · have a1 : ¬ ((j : ℤ) - fpos true (j₀ + 1) = 0) := by simp [fpos]; omega
      have a2 : ¬ (-1 - (j : ℤ) - fpos true (j₀ + 1) = 0) := by simp [fpos]; omega
      simp only [a1, a2, ↓reduceIte]

end Fold

/-! ## Transitions that respect the endmarker by construction -/

section Wrap

variable {Γ Q : Type} {k : ℕ}

/-- A transition given by a transformation of the contents of each scanned cell and a move of each head. On the
endmarker (`none`) nothing is written and a left move is replaced by a stay. -/
def wrap (s : Fin (k + 1) → Option (FCell Γ))
    (r : Q × (Fin (k + 1) → FCell Γ → FCell Γ) × (Fin (k + 1) → Paper.Move)) :
    Q × (Fin (k + 1) → Option (FCell Γ)) × (Fin (k + 1) → Paper.Move) :=
  (r.1, fun i => (s i).map (r.2.1 i),
    fun i => if (s i).isNone = true ∧ r.2.2 i = Paper.Move.left then Paper.Move.stay else r.2.2 i)

theorem wrap_legal (s : Fin (k + 1) → Option (FCell Γ))
    (r : Q × (Fin (k + 1) → FCell Γ → FCell Γ) × (Fin (k + 1) → Paper.Move)) (i : Fin (k + 1)) :
    ((wrap s r).2.1 i = none ↔ s i = none) ∧ (s i = none → (wrap s r).2.2 i ≠ Paper.Move.left) := by
  refine ⟨Option.map_eq_none_iff, fun hs => ?_⟩
  show (if (s i).isNone = true ∧ r.2.2 i = Paper.Move.left then Paper.Move.stay else r.2.2 i) ≠ _
  split_ifs with hc
  · intro h
    cases h
  · intro hl
    exact hc ⟨by rw [hs]; rfl, hl⟩

theorem wrap_move {s : Fin (k + 1) → Option (FCell Γ)}
    {r : Q × (Fin (k + 1) → FCell Γ → FCell Γ) × (Fin (k + 1) → Paper.Move)} {i : Fin (k + 1)}
    (h : (s i).isNone = true → r.2.2 i ≠ Paper.Move.left) : (wrap s r).2.2 i = r.2.2 i := by
  show (if (s i).isNone = true ∧ r.2.2 i = Paper.Move.left then Paper.Move.stay else r.2.2 i) = _
  split_ifs with hc
  · exact absurd hc.2 (h hc.1)
  · rfl

end Wrap

/-- A partial inverse of an injection. -/
noncomputable def pinv {α β : Type} (f : α → β) (b : β) : Option α :=
  open Classical in if h : ∃ a, f a = b then some h.choose else none

theorem pinv_apply {α β : Type} {f : α → β} (hf : Function.Injective f) (a : α) : pinv f (f a) = some a := by
  have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
  simp only [pinv, hex, ↓reduceDIte]
  exact congrArg some (hf (Exists.choose_spec hex))

section Compiler

variable (V : NMachine) (k : ℕ) (ι : V.K → Fin (k + 1)) (Boot : Type) [Fintype Boot] (b₀ : Boot)

/-- The states of the compiled machine: set-up states, or a state of `V` with one side bit for each of its tapes. -/
abbrev L2PQ : Type := Boot ⊕ (V.Q × (V.K → Bool))

/-- The configurations of the compiled machine. -/
abbrev L2PConf : Type :=
  Paper.Cfg k (Option (FCell V.Γ)) (L2PQ V Boot) (some (default, default, false))

/-- The simulation of the transition value `o` of `V`, when the scanned cells are `s` and the side bits `neg`. -/
noncomputable def simRaw (s : Fin (k + 1) → Option (FCell V.Γ)) (neg : V.K → Bool)
    (o : V.Q × (V.K → V.Γ) × (V.K → HeadMove)) :
    L2PQ V Boot × (Fin (k + 1) → FCell V.Γ → FCell V.Γ) × (Fin (k + 1) → Paper.Move) :=
  (Sum.inr (o.1, fun κ => (phys (neg κ) (cmark (s (ι κ))) (o.2.2 κ)).2),
    fun i => match pinv ι i with
      | some κ => wr (neg κ) (o.2.1 κ)
      | none => id,
    fun i => match pinv ι i with
      | some κ => (phys (neg κ) (cmark (s (ι κ))) (o.2.2 κ)).1
      | none => Paper.Move.stay)

variable (boot : Boot → (Fin (k + 1) → Option (FCell V.Γ)) →
    L2PQ V Boot × (Fin (k + 1) → FCell V.Γ → FCell V.Γ) × (Fin (k + 1) → Paper.Move))

/-- The compiled one-way machine: the set-up program `boot` on the states `Boot`, then the folded simulation. -/
noncomputable def l2p : Paper.NTM where
  k := k
  Γ := Option (FCell V.Γ)
  blank := some (default, default, false)
  marker := none
  bit := fun b => some (V.inputSymbol b, default, false)
  bit_injective := fun a b h => V.input_injective (congrArg Prod.fst (Option.some.inj h))
  bit_ne_blank := fun b h => V.input_ne_blank b (congrArg Prod.fst (Option.some.inj h))
  bit_ne_marker := fun b h => by cases h
  marker_ne_blank := fun h => by cases h
  Q := L2PQ V Boot
  start := Sum.inl b₀
  δ := fun q s =>
    match q with
    | Sum.inl b => [wrap s (boot b s)]
    | Sum.inr qn => (V.code qn.1 fun κ => rd (qn.2 κ) (s (ι κ))).map fun o => wrap s (simRaw V k ι Boot s qn.2 o)
  accept := fun q =>
    match q with
    | Sum.inl _ => false
    | Sum.inr qn => V.accept qn.1
  legal := by
    intro q s o ho i
    cases q with
    | inl b =>
      obtain rfl := List.mem_singleton.1 ho
      exact wrap_legal s _ i
    | inr qn =>
      obtain ⟨o', -, rfl⟩ := List.mem_map.1 ho
      exact wrap_legal s _ i

/-- The side bits stored in a state. -/
def negOf : L2PQ V Boot → V.K → Bool
  | Sum.inl _ => fun _ => false
  | Sum.inr qn => qn.2

/-- The relation of the simulation: the state of `V` with some side bits, and every tape of `V` folded on its
one-way tape. -/
def L2PRel (d : Cfg V.K V.Γ V.Q) (c : L2PConf V k Boot) : Prop :=
  ∃ neg : V.K → Bool, c.q = Sum.inr (d.q, neg) ∧ ∀ κ, FR (d.tapes κ) (neg κ) (c.head (ι κ)) (c.tape (ι κ))

/-- The translation of a transition value. -/
noncomputable def l2pLabel (c : L2PConf V k Boot) (o : V.Q × (V.K → V.Γ) × (V.K → HeadMove)) :
    L2PQ V Boot × (Fin (k + 1) → Option (FCell V.Γ)) × (Fin (k + 1) → Paper.Move) :=
  wrap c.scan (simRaw V k ι Boot c.scan (negOf V Boot c.q) o)

variable {V k ι Boot}

omit [Fintype Boot] in
theorem simRaw_write (hι : Function.Injective ι) (s : Fin (k + 1) → Option (FCell V.Γ)) (neg : V.K → Bool)
    (o : V.Q × (V.K → V.Γ) × (V.K → HeadMove)) (κ : V.K) :
    (simRaw V k ι Boot s neg o).2.1 (ι κ) = wr (neg κ) (o.2.1 κ) := by
  show (match pinv ι (ι κ) with
    | some κ => wr (neg κ) (o.2.1 κ)
    | none => id) = _
  rw [pinv_apply hι]

omit [Fintype Boot] in
theorem simRaw_move (hι : Function.Injective ι) (s : Fin (k + 1) → Option (FCell V.Γ)) (neg : V.K → Bool)
    (o : V.Q × (V.K → V.Γ) × (V.K → HeadMove)) (κ : V.K) :
    (simRaw V k ι Boot s neg o).2.2 (ι κ) = (phys (neg κ) (cmark (s (ι κ))) (o.2.2 κ)).1 := by
  show (match pinv ι (ι κ) with
    | some κ => (phys (neg κ) (cmark (s (ι κ))) (o.2.2 κ)).1
    | none => Paper.Move.stay) = _
  rw [pinv_apply hι]

omit [Fintype Boot] in
theorem l2p_scanned {d : Cfg V.K V.Γ V.Q} {c : L2PConf V k Boot} {neg : V.K → Bool}
    (hF : ∀ κ, FR (d.tapes κ) (neg κ) (c.head (ι κ)) (c.tape (ι κ))) :
    (fun κ => rd (neg κ) (c.scan (ι κ))) = V.scanned d :=
  funext fun κ => (hF κ).rd_eq

omit [Fintype Boot] in
theorem l2p_scan_isNone {d : Cfg V.K V.Γ V.Q} {c : L2PConf V k Boot} {neg : V.K → Bool}
    (hF : ∀ κ, FR (d.tapes κ) (neg κ) (c.head (ι κ)) (c.tape (ι κ))) (κ : V.K) :
    ¬ ((c.scan (ι κ)).isNone = true) := by
  obtain ⟨x, hx⟩ := (hF κ).scan_some
  have : c.scan (ι κ) = some x := hx
  rw [this]
  simp

variable (V k ι Boot)

/-- The step-for-step folded simulation with one-to-one transition values. -/
noncomputable def l2pBisim (hι : Function.Injective ι) :
    Bisim (lsys V) (Paper.psys (l2p V k ι Boot b₀ boot)) where
  R := L2PRel V k ι Boot
  φ := fun _ c o => l2pLabel V k ι Boot c o
  fwd_en := by
    intro (d : Cfg V.K V.Γ V.Q) (c : L2PConf V k Boot) (o : V.Q × (V.K → V.Γ) × (V.K → HeadMove)) hR ho
    obtain ⟨neg, hq, hF⟩ := hR
    show l2pLabel V k ι Boot c o ∈ (l2p V k ι Boot b₀ boot).δ c.q c.scan
    unfold l2pLabel
    rw [hq]
    show _ ∈ (V.code d.q fun κ => rd (neg κ) (c.scan (ι κ))).map
      fun o => wrap c.scan (simRaw V k ι Boot c.scan neg o)
    rw [l2p_scanned hF]
    exact List.mem_map_of_mem (f := fun o => wrap c.scan (simRaw V k ι Boot c.scan neg o)) ho
  fwd_R := by
    intro (d : Cfg V.K V.Γ V.Q) (c : L2PConf V k Boot) (o : V.Q × (V.K → V.Γ) × (V.K → HeadMove)) hR _
    obtain ⟨neg, hq, hF⟩ := hR
    have hneg : negOf V Boot c.q = neg := by rw [hq]; rfl
    refine ⟨fun κ => (phys (neg κ) (cmark (c.scan (ι κ))) (o.2.2 κ)).2, ?_, fun κ => ?_⟩
    · show (l2pLabel V k ι Boot c o).1 = _
      unfold l2pLabel
      rw [hneg]
      rfl
    · have hstep := (hF κ).step (o.2.1 κ) (o.2.2 κ)
      have hm : (l2pLabel V k ι Boot c o).2.2 (ι κ) = (phys (neg κ) (cmark (c.scan (ι κ))) (o.2.2 κ)).1 := by
        unfold l2pLabel
        rw [wrap_move (fun h => absurd h (l2p_scan_isNone hF κ)), simRaw_move hι, hneg]
      have hw : (l2pLabel V k ι Boot c o).2.1 (ι κ) = (c.scan (ι κ)).map (wr (neg κ) (o.2.1 κ)) := by
        unfold l2pLabel
        show (c.scan (ι κ)).map ((simRaw V k ι Boot c.scan (negOf V Boot c.q) o).2.1 (ι κ)) = _
        rw [simRaw_write hι, hneg]
      show FR ((o.2.2 κ).apply ((d.tapes κ).write (o.2.1 κ))) _
        (((l2pLabel V k ι Boot c o).2.2 (ι κ)).apply (c.head (ι κ)))
        (Function.update (c.tape (ι κ)) (c.head (ι κ)) ((l2pLabel V k ι Boot c o).2.1 (ι κ)))
      rw [hm, hw]
      exact hstep
  bwd := by
    intro (d : Cfg V.K V.Γ V.Q) (c : L2PConf V k Boot)
      (l' : L2PQ V Boot × (Fin (k + 1) → Option (FCell V.Γ)) × (Fin (k + 1) → Paper.Move)) hR hl'
    obtain ⟨neg, hq, hF⟩ := hR
    have h : l' ∈ (l2p V k ι Boot b₀ boot).δ c.q c.scan := hl'
    rw [hq] at h
    have h' : l' ∈ (V.code d.q fun κ => rd (neg κ) (c.scan (ι κ))).map
      fun o => wrap c.scan (simRaw V k ι Boot c.scan neg o) := h
    rw [l2p_scanned hF] at h'
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h'
    refine ⟨o, ho, ?_⟩
    unfold l2pLabel
    rw [hq]
    rfl
  inj := by
    intro (d : Cfg V.K V.Γ V.Q) (c : L2PConf V k Boot) (o₁ : V.Q × (V.K → V.Γ) × (V.K → HeadMove))
      (o₂ : V.Q × (V.K → V.Γ) × (V.K → HeadMove)) hR _ _ he
    obtain ⟨neg, hq, hF⟩ := hR
    change l2pLabel V k ι Boot c o₁ = l2pLabel V k ι Boot c o₂ at he
    have hneg : negOf V Boot c.q = neg := by rw [hq]; rfl
    unfold l2pLabel at he
    rw [hneg] at he
    have h1 : (Sum.inr (o₁.1, fun κ => (phys (neg κ) (cmark (c.scan (ι κ))) (o₁.2.2 κ)).2) : L2PQ V Boot) =
        Sum.inr (o₂.1, fun κ => (phys (neg κ) (cmark (c.scan (ι κ))) (o₂.2.2 κ)).2) := congrArg Prod.fst he
    have h1' := Prod.mk.inj (Sum.inr.inj h1)
    have hw : o₁.2.1 = o₂.2.1 := by
      funext κ
      have h2 : (c.scan (ι κ)).map ((simRaw V k ι Boot c.scan neg o₁).2.1 (ι κ)) =
          (c.scan (ι κ)).map ((simRaw V k ι Boot c.scan neg o₂).2.1 (ι κ)) :=
        congrFun (congrArg (fun l => l.2.1) he) (ι κ)
      rw [simRaw_write hι, simRaw_write hι] at h2
      obtain ⟨x, hx⟩ := (hF κ).scan_some
      have hx' : c.scan (ι κ) = some x := hx
      rw [hx', Option.map_some, Option.map_some] at h2
      exact wr_injective (neg κ) x (Option.some.inj h2)
    have hm : o₁.2.2 = o₂.2.2 := by
      funext κ
      have h3 : (wrap c.scan (simRaw V k ι Boot c.scan neg o₁)).2.2 (ι κ) =
          (wrap c.scan (simRaw V k ι Boot c.scan neg o₂)).2.2 (ι κ) :=
        congrFun (congrArg (fun l => l.2.2) he) (ι κ)
      rw [wrap_move (fun h => absurd h (l2p_scan_isNone hF κ)),
        wrap_move (fun h => absurd h (l2p_scan_isNone hF κ)), simRaw_move hι, simRaw_move hι] at h3
      exact phys_injective _ _ (Prod.ext h3 (congrFun h1'.2 κ))
    exact Prod.ext h1'.1 (Prod.ext hw hm)

theorem l2p_acc {d : Cfg V.K V.Γ V.Q} {c : L2PConf V k Boot} (hR : L2PRel V k ι Boot d c) :
    (l2p V k ι Boot b₀ boot).accept c.q = V.accept d.q := by
  obtain ⟨neg, hq, -⟩ := hR
  rw [hq]
  rfl

/-- In a set-up state exactly one transition value is enabled. -/
theorem l2p_boot_en {c : L2PConf V k Boot} {b : Boot} (hq : c.q = Sum.inl b)
    (l : L2PQ V Boot × (Fin (k + 1) → Option (FCell V.Γ)) × (Fin (k + 1) → Paper.Move)) :
    (Paper.psys (l2p V k ι Boot b₀ boot)).en c l ↔ l = wrap c.scan (boot b c.scan) := by
  show l ∈ (l2p V k ι Boot b₀ boot).δ c.q c.scan ↔ _
  rw [hq]
  exact List.mem_singleton

theorem l2p_code_length (hV : ∀ q s, (V.code q s).length ≤ 1) (q : L2PQ V Boot)
    (s : Fin (k + 1) → Option (FCell V.Γ)) : ((l2p V k ι Boot b₀ boot).δ q s).length ≤ 1 := by
  cases q with
  | inl b => exact le_rfl
  | inr qn =>
    exact le_of_eq_of_le
      (List.length_map (as := V.code qn.1 fun κ => rd (qn.2 κ) (s (ι κ)))
        (fun o => wrap s (simRaw V k ι Boot s qn.2 o))) (hV _ _)

end Compiler

end StandardMTBridge
