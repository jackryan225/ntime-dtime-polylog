import StandardMTBridge.DeterministicBridge

/-!
# Guess layout: a prefix-encoded `C1Challenge` verifier, run on a pair `(x, w)` of the textbook model

The `C1Challenge` verifier `V` reads `withGuess w x` (each guess bit `b` as `true, b`, then `false`, then `x`) on its
input tape. The textbook verifier gets `x` on tape `0` and `w` on the guess tape `g`. The origin of the folded input
tape of `V` is put on the first letter of `x`: the positive track is then `x`, exactly as it stands on tape `0`, and
the negative track must hold the reversal of the encoded prefix, `false, …` (`negTrack`). The set-up program `boot4`

* steps right on every tape (`go`) and marks the first cells; on tape `0` it also writes the delimiter on the
  negative track and steps right (`mark`);
* runs to the right end of the guess (`runR`);
* walks the guess leftwards and writes, for each guess bit `b`, the two symbols `b`, `true` on the negative track of
  tape `0` (`copyA`, `copyB`);
* at the endmarker of the guess tape steps left on tape `0` and starts `V`, with the side bit of the input tape set.

It takes `3 |w| + 4` steps and creates no branching. The guess tape is not a tape of the simulation afterwards.
-/

namespace StandardMTBridge

open C1Challenge Turing

/-! ## Lists and folded tapes -/

section Lists

variable {Γ : Type}

/-- The negative track for the guess `w`: the reversal of the encoded prefix `pairs(w), false`. -/
def negTrack (sym : Bool → Γ) (w : List Bool) : List Γ :=
  (((w.flatMap fun b => [true, b]) ++ [false]).map sym).reverse

theorem negTrack_nil (sym : Bool → Γ) : negTrack sym [] = [sym false] := rfl

theorem negTrack_cons (sym : Bool → Γ) (b : Bool) (v : List Bool) :
    negTrack sym (b :: v) = negTrack sym v ++ [sym b] ++ [sym true] := by
  simp [negTrack]

theorem negTrack_length (sym : Bool → Γ) (w : List Bool) : (negTrack sym w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b v ih =>
    rw [negTrack_cons, List.length_append, List.length_append, ih]
    simp
    omega

theorem withGuess_map (sym : Bool → Γ) (w x : List Bool) :
    (withGuess w x).map sym = (negTrack sym w).reverse ++ x.map sym := by
  simp [withGuess, negTrack]

variable [Inhabited Γ]

/-- A two-way tape whose head is on the first letter of `N.reverse ++ rest`, folded at the first letter of `rest`. -/
theorem FR_mk₁_shift (N rest : List Γ) (hN : 1 ≤ N.length) :
    FR (Tape.mk₁ (N.reverse ++ rest)) true N.length (ftape rest N) := by
  refine ⟨hN, fun j => ?_⟩
  have hf : fpos true N.length = -(N.length : ℤ) := by simp [fpos]
  have e1 : (j : ℤ) - fpos true N.length = ((j + N.length : ℕ) : ℤ) := by rw [hf]; omega
  have hp : (N.reverse ++ rest).getD (j + N.length) default = rest.getD j default := by
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  rw [e1, nth_mk₁_nat, hp]
  show some (rest.getD j default, N.getD j default, decide (j = 0)) =
    some (rest.getD j default, (Tape.mk₁ (N.reverse ++ rest)).nth (-1 - (j : ℤ) - fpos true N.length),
      decide (j = 0))
  rcases Nat.lt_or_ge j N.length with hlt | hge
  · have e2 : -1 - (j : ℤ) - fpos true N.length = ((N.length - 1 - j : ℕ) : ℤ) := by rw [hf]; omega
    have hn : (N.reverse ++ rest).getD (N.length - 1 - j) default = N.getD j default := by
      rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_reverse (by omega)]
      have : N.length - 1 - (N.length - 1 - j) = j := by omega
      rw [this]
    rw [e2, nth_mk₁_nat, hn]
  · have e2 : -1 - (j : ℤ) - fpos true N.length = Int.negSucc (j - N.length) := by
      rw [hf, Int.negSucc_eq]
      omega
    have hn : N.getD j default = default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rfl
    rw [e2, nth_mk₁_neg, hn]

/-- Writing on the negative track of the first cell after the negative track. -/
theorem ftape_snoc (p N : List Γ) (a : Γ) :
    Function.update (ftape p N) (N.length + 1) ((ftape p N (N.length + 1)).map (wr true a)) =
      ftape p (N ++ [a]) := by
  funext n
  cases n with
  | zero => rw [Function.update_of_ne (by omega)]; rfl
  | succ j =>
    by_cases hj : j = N.length
    · subst hj
      rw [Function.update_self]
      show some (wr true a (p.getD N.length default, N.getD N.length default, decide (N.length = 0))) =
        some (p.getD N.length default, (N ++ [a]).getD N.length default, decide (N.length = 0))
      rw [List.getD_append_right _ _ _ _ le_rfl]
      simp [wr]
    · rw [Function.update_of_ne (by omega)]
      show some (p.getD j default, N.getD j default, decide (j = 0)) =
        some (p.getD j default, (N ++ [a]).getD j default, decide (j = 0))
      have : (N ++ [a]).getD j default = N.getD j default := by
        rcases Nat.lt_or_ge j N.length with hlt | hge
        · rw [List.getD_append _ _ _ _ hlt]
        · rw [List.getD_append_right _ _ _ _ hge, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none hge, List.getElem?_eq_none (by simp; omega)]
      rw [this]

/-- Marking the first cell of an initial tape, with at most one symbol put on its negative track. -/
theorem inputTape_mark (sym : Bool → Γ) (u : List Bool) (f : FCell Γ → FCell Γ) (N : List Γ)
    (hf : ∀ a : Γ, f (a, default, false) = (a, N.getD 0 default, true)) (hN : N.length ≤ 1) :
    Function.update
        (Paper.inputTape (none : Option (FCell Γ)) (some (default, default, false))
          (fun b => some (sym b, default, false)) u) 1
        ((Paper.inputTape (none : Option (FCell Γ)) (some (default, default, false))
          (fun b => some (sym b, default, false)) u 1).map f) =
      ftape (u.map sym) N := by
  funext n
  cases n with
  | zero => rw [Function.update_of_ne (by omega)]; rfl
  | succ j =>
    by_cases hj : j = 0
    · subst hj
      rw [Function.update_self, inputTape_l2p, Option.map_some, hf]
      rfl
    · rw [Function.update_of_ne (by omega), inputTape_l2p]
      show some ((u.map sym).getD j default, default, false) =
        some ((u.map sym).getD j default, N.getD j default, decide (j = 0))
      have h1 : N.getD j default = default := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      have h2 : decide (j = 0) = false := by simp [hj]
      rw [h1, h2]

end Lists

/-! ## The set-up program -/

/-- The states of the set-up program. -/
inductive B4
  | go
  | mark
  | runR
  | copyA
  | copyB
  deriving DecidableEq

instance : Fintype B4 := ⟨{.go, .mark, .runR, .copyA, .copyB}, fun x => by cases x <;> simp⟩

section

variable (V : NMachine) (k : ℕ) (ι : V.K → Fin (k + 1)) (g : Fin (k + 1))

open Classical in
/-- The set-up program; `g` is the guess tape. -/
noncomputable def boot4 : B4 → (Fin (k + 1) → Option (FCell V.Γ)) →
    L2PQ V B4 × (Fin (k + 1) → FCell V.Γ → FCell V.Γ) × (Fin (k + 1) → Paper.Move)
  | .go, _ => (Sum.inl .mark, fun _ => id, fun _ => Paper.Move.right)
  | .mark, _ => (Sum.inl .runR,
      fun i => if i = 0 then fun c => wr true (V.inputSymbol false) (setMark c) else setMark,
      fun i => if i = 0 then Paper.Move.right else Paper.Move.stay)
  | .runR, s =>
    if rd false (s g) = default then
      (Sum.inl .copyA, fun _ => id, fun i => if i = g then Paper.Move.left else Paper.Move.stay)
    else
      (Sum.inl .runR, fun _ => id, fun i => if i = g then Paper.Move.right else Paper.Move.stay)
  | .copyA, s =>
    if s g = none then
      (Sum.inr (V.initialState, fun κ => decide (κ = V.inputTape)), fun _ => id,
        fun i => if i = 0 then Paper.Move.left else Paper.Move.stay)
    else
      (Sum.inl .copyB, fun i => if i = 0 then wr true (rd false (s g)) else id,
        fun i => if i = 0 then Paper.Move.right else if i = g then Paper.Move.left else Paper.Move.stay)
  | .copyB, _ => (Sum.inl .copyA, fun i => if i = 0 then wr true (V.inputSymbol true) else id,
      fun i => if i = 0 then Paper.Move.right else Paper.Move.stay)

/-- The compiled one-way machine for a prefix verifier. -/
noncomputable abbrev l2pV : Paper.NTM := l2p V k ι B4 B4.go (boot4 V k g)

/-- The configurations of the compiled machine. -/
abbrev C4 : Type := L2PConf V k B4

variable {V k}

/-- The effect of a set-up transition. -/
def pnext (c : C4 V k)
    (r : L2PQ V B4 × (Fin (k + 1) → FCell V.Γ → FCell V.Γ) × (Fin (k + 1) → Paper.Move)) : C4 V k :=
  c.apply (wrap c.scan r)

theorem pnext_head {c : C4 V k}
    {r : L2PQ V B4 × (Fin (k + 1) → FCell V.Γ → FCell V.Γ) × (Fin (k + 1) → Paper.Move)} {i : Fin (k + 1)}
    {m : Paper.Move} (hm : r.2.2 i = m) (h : c.scan i = none → m ≠ Paper.Move.left) :
    (pnext c r).head i = m.apply (c.head i) := by
  subst hm
  show ((wrap c.scan r).2.2 i).apply (c.head i) = _
  rw [wrap_move (fun hn => h (Option.isNone_iff_eq_none.1 hn))]

theorem pnext_tape_id {c : C4 V k}
    {r : L2PQ V B4 × (Fin (k + 1) → FCell V.Γ → FCell V.Γ) × (Fin (k + 1) → Paper.Move)} {i : Fin (k + 1)}
    (h : r.2.1 i = id) : (pnext c r).tape i = c.tape i := by
  show Function.update (c.tape i) (c.head i) ((c.scan i).map (r.2.1 i)) = c.tape i
  rw [h]
  have hid : (c.scan i).map id = c.scan i := by cases c.scan i <;> rfl
  rw [hid]
  exact Function.update_eq_self _ _

theorem pnext_tape {c : C4 V k}
    {r : L2PQ V B4 × (Fin (k + 1) → FCell V.Γ → FCell V.Γ) × (Fin (k + 1) → Paper.Move)} {i : Fin (k + 1)}
    {f : FCell V.Γ → FCell V.Γ} (h : r.2.1 i = f) :
    (pnext c r).tape i = Function.update (c.tape i) (c.head i) ((c.tape i (c.head i)).map f) := by
  subst h
  rfl

variable {g}

/-- One set-up step. -/
theorem boot4_step {c : C4 V k} {b : B4} (hq : c.q = Sum.inl b) :
    (Paper.psys (l2pV V k ι g)).Reach c 1 (pnext c (boot4 V k g b c.scan)) :=
  Sys.Reach.step (A := Paper.psys (l2pV V k ι g)) ((l2p_boot_en V k ι B4 B4.go (boot4 V k g) hq _).2 rfl)

theorem getD_sym_eq_default (w : List Bool) (j : ℕ) :
    (w.map V.inputSymbol).getD j default = default ↔ w.length ≤ j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases Nat.lt_or_ge j w.length with h | h
  · rw [List.getElem?_eq_getElem h]
    constructor
    · intro he
      exact absurd he (V.input_ne_blank _)
    · intro hle
      omega
  · rw [List.getElem?_eq_none h]
    exact ⟨fun _ => h, fun _ => rfl⟩

/-- Running to the right end of the guess, then one step back. -/
theorem runR_loop (w : List Bool) : ∀ (n : ℕ) (c : C4 V k), c.q = Sum.inl B4.runR →
    c.head g + n = w.length + 1 → 1 ≤ c.head g → c.tape g = ftape (w.map V.inputSymbol) [] →
    ∃ c' : C4 V k, (Paper.psys (l2pV V k ι g)).Reach c (n + 1) c' ∧ c'.q = Sum.inl B4.copyA ∧
      c'.head g = w.length ∧ c'.tape = c.tape ∧ ∀ i, i ≠ g → c'.head i = c.head i
  | 0, c, hq, hn, _, ht => by
    have hh : c.head g = w.length + 1 := by omega
    have hs : c.scan g = ftape (w.map V.inputSymbol) [] (w.length + 1) := by
      show c.tape g (c.head g) = _
      rw [ht, hh]
    have hrd : rd false (c.scan g) = default := by
      rw [hs]
      show (w.map V.inputSymbol).getD w.length default = default
      exact (getD_sym_eq_default w w.length).2 le_rfl
    have ho : boot4 V k g B4.runR c.scan =
        (Sum.inl B4.copyA, fun _ => id, fun i => if i = g then Paper.Move.left else Paper.Move.stay) := by
      simp only [boot4, hrd, ↓reduceIte]
    have hr := boot4_step (ι := ι) (g := g) hq
    rw [ho] at hr
    set c₁ : C4 V k := pnext c
      (Sum.inl B4.copyA, fun _ => id, fun i => if i = g then Paper.Move.left else Paper.Move.stay) with hc₁
    refine ⟨c₁, hr, rfl, ?_, funext fun i => pnext_tape_id rfl, fun i hi => ?_⟩
    · rw [hc₁, pnext_head (m := Paper.Move.left) (by simp) (by intro hn'; rw [hs] at hn'; cases hn'), hh]
      rfl
    · rw [hc₁, pnext_head (m := Paper.Move.stay) (by simp [hi]) (by intro _ h; cases h)]
      rfl
  | n + 1, c, hq, hn, h1, ht => by
    obtain ⟨j, hj⟩ : ∃ j, c.head g = j + 1 := ⟨c.head g - 1, by omega⟩
    have hs : c.scan g = ftape (w.map V.inputSymbol) [] (j + 1) := by
      show c.tape g (c.head g) = _
      rw [ht, hj]
    have hrd : ¬ (rd false (c.scan g) = default) := by
      rw [hs]
      show ¬ ((w.map V.inputSymbol).getD j default = default)
      rw [getD_sym_eq_default]
      omega
    have ho : boot4 V k g B4.runR c.scan =
        (Sum.inl B4.runR, fun _ => id, fun i => if i = g then Paper.Move.right else Paper.Move.stay) := by
      simp only [boot4, hrd, ↓reduceIte]
    have hr := boot4_step (ι := ι) (g := g) hq
    rw [ho] at hr
    set c₁ : C4 V k := pnext c
      (Sum.inl B4.runR, fun _ => id, fun i => if i = g then Paper.Move.right else Paper.Move.stay) with hc₁
    have h1h : c₁.head g = j + 2 := by
      rw [hc₁, pnext_head (m := Paper.Move.right) (by simp) (by intro _ h; cases h), hj]
      rfl
    have h1t : c₁.tape = c.tape := funext fun i => pnext_tape_id rfl
    have h1o : ∀ i, i ≠ g → c₁.head i = c.head i := by
      intro i hi
      rw [hc₁, pnext_head (m := Paper.Move.stay) (by simp [hi]) (by intro _ h; cases h)]
      rfl
    obtain ⟨c', hr', hq', hh', ht', ho'⟩ := runR_loop w n c₁ rfl (by omega) (by omega) (by rw [h1t]; exact ht)
    refine ⟨c', ?_, hq', hh', ht'.trans h1t, fun i hi => (ho' i hi).trans (h1o i hi)⟩
    have he : n + 1 + 1 = 1 + (n + 1) := by omega
    rw [he]
    exact hr.trans hr'

/-- Copying the guess, from its last bit to its first, onto the negative track of tape `0`. `ur` is the reversal of
the part of the guess that is still to be copied, `v` the part already copied. -/
theorem copy_loop (hg : g ≠ 0) (X : List V.Γ) : ∀ (ur v : List Bool) (c : C4 V k), c.q = Sum.inl B4.copyA →
    c.head g = ur.length → c.tape g = ftape ((ur.reverse ++ v).map V.inputSymbol) [] →
    c.head 0 = (negTrack V.inputSymbol v).length + 1 → c.tape 0 = ftape X (negTrack V.inputSymbol v) →
    ∃ c' : C4 V k, (Paper.psys (l2pV V k ι g)).Reach c (2 * ur.length) c' ∧ c'.q = Sum.inl B4.copyA ∧
      c'.head g = 0 ∧ c'.tape g = c.tape g ∧
      c'.head 0 = (negTrack V.inputSymbol (ur.reverse ++ v)).length + 1 ∧
      c'.tape 0 = ftape X (negTrack V.inputSymbol (ur.reverse ++ v)) ∧
      ∀ i, i ≠ 0 → i ≠ g → c'.head i = c.head i ∧ c'.tape i = c.tape i
  | [], v, c, hq, hhg, _, hh0, ht0 =>
    ⟨c, Sys.Reach.refl _, hq, hhg, rfl, by simpa using hh0, by simpa using ht0, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | b :: ur, v, c, hq, hhg, htg, hh0, ht0 => by
    have hw : (b :: ur).reverse ++ v = ur.reverse ++ b :: v := by simp
    rw [hw] at htg ⊢
    have hhg' : c.head g = ur.length + 1 := hhg
    -- the scanned cell of the guess tape
    have hsg : c.scan g = some (V.inputSymbol b, default, decide (ur.length = 0)) := by
      show c.tape g (c.head g) = _
      rw [htg, hhg']
      show some (((ur.reverse ++ b :: v).map V.inputSymbol).getD ur.length default,
        ([] : List V.Γ).getD ur.length default, decide (ur.length = 0)) = _
      have h1 : ((ur.reverse ++ b :: v).map V.inputSymbol).getD ur.length default = V.inputSymbol b := by
        rw [List.map_append, List.getD_append_right _ _ _ _ (by simp)]
        simp
      have h2 : ([] : List V.Γ).getD ur.length default = default := rfl
      rw [h1, h2]
    have hnone : ¬ (c.scan g = none) := by rw [hsg]; exact fun h => by cases h
    have hrd : rd false (c.scan g) = V.inputSymbol b := by rw [hsg]; rfl
    have ho : boot4 V k g B4.copyA c.scan =
        (Sum.inl B4.copyB, fun i => if i = 0 then wr true (V.inputSymbol b) else id,
          fun i => if i = 0 then Paper.Move.right else if i = g then Paper.Move.left else Paper.Move.stay) := by
      simp only [boot4, hnone, hrd, ↓reduceIte]
    have hr1 := boot4_step (ι := ι) (g := g) hq
    rw [ho] at hr1
    set c₁ : C4 V k := pnext c (Sum.inl B4.copyB, fun i => if i = 0 then wr true (V.inputSymbol b) else id,
      fun i => if i = 0 then Paper.Move.right else if i = g then Paper.Move.left else Paper.Move.stay) with hc₁
    have h1h0 : c₁.head 0 = (negTrack V.inputSymbol v ++ [V.inputSymbol b]).length + 1 := by
      rw [hc₁, pnext_head (m := Paper.Move.right) (by simp) (by intro _ h; cases h), hh0]
      simp [Paper.Move.apply]
    have h1t0 : c₁.tape 0 = ftape X (negTrack V.inputSymbol v ++ [V.inputSymbol b]) := by
      rw [hc₁, pnext_tape (f := wr true (V.inputSymbol b)) (by simp), ht0, hh0]
      exact ftape_snoc _ _ _
    have h1hg : c₁.head g = ur.length := by
      rw [hc₁, pnext_head (m := Paper.Move.left) (by simp [hg]) (by intro hn; exact absurd hn hnone), hhg']
      rfl
    have h1tg : c₁.tape g = c.tape g := pnext_tape_id (by simp [hg])
    have h1o : ∀ i, i ≠ 0 → i ≠ g → c₁.head i = c.head i ∧ c₁.tape i = c.tape i := by
      intro i hi hig
      refine ⟨?_, pnext_tape_id (by simp [hi])⟩
      rw [hc₁, pnext_head (m := Paper.Move.stay) (by simp [hi, hig]) (by intro _ h; cases h)]
      rfl
    -- the second symbol of the pair
    have hr2 := boot4_step (ι := ι) (g := g) (c := c₁) (b := B4.copyB) rfl
    set c₂ : C4 V k := pnext c₁ (boot4 V k g B4.copyB c₁.scan) with hc₂
    have h2h0 : c₂.head 0 = (negTrack V.inputSymbol (b :: v)).length + 1 := by
      rw [hc₂, pnext_head (m := Paper.Move.right) (by simp [boot4]) (by intro _ h; cases h), h1h0,
        negTrack_cons]
      simp [Paper.Move.apply]
    have h2t0 : c₂.tape 0 = ftape X (negTrack V.inputSymbol (b :: v)) := by
      rw [hc₂, pnext_tape (f := wr true (V.inputSymbol true)) (by simp [boot4]), h1t0, h1h0, negTrack_cons]
      exact ftape_snoc _ _ _
    have h2hg : c₂.head g = ur.length := by
      rw [hc₂, pnext_head (m := Paper.Move.stay) (by simp [boot4, hg]) (by intro _ h; cases h), h1hg]
      rfl
    have h2tg : c₂.tape g = c₁.tape g := pnext_tape_id (by simp [boot4, hg])
    have h2o : ∀ i, i ≠ 0 → i ≠ g → c₂.head i = c₁.head i ∧ c₂.tape i = c₁.tape i := by
      intro i hi hig
      refine ⟨?_, pnext_tape_id (by simp [boot4, hi])⟩
      rw [hc₂, pnext_head (m := Paper.Move.stay) (by simp [boot4, hi]) (by intro _ h; cases h)]
      rfl
    obtain ⟨c', hr, hq', hhg'', htg', hh0', ht0', ho'⟩ :=
      copy_loop hg X ur (b :: v) c₂ rfl h2hg (by rw [h2tg, h1tg]; exact htg) h2h0 h2t0
    refine ⟨c', ?_, hq', hhg'', by rw [htg', h2tg, h1tg], hh0', ht0', fun i hi hig => ?_⟩
    · have he : 2 * (b :: ur).length = 1 + 1 + 2 * ur.length := by simp; omega
      rw [he]
      exact (hr1.trans hr2).trans hr
    · exact ⟨((ho' i hi hig).1.trans (h2o i hi hig).1).trans (h1o i hi hig).1,
        ((ho' i hi hig).2.trans (h2o i hi hig).2).trans (h1o i hi hig).2⟩

/-- The whole set-up: from the initial configuration on the pair `(x, w)` (tape `0` holds `x`, tape `g` holds `w`), in
`3 |w| + 4` steps, to a configuration related to the initial configuration of `V` on `withGuess w x`. -/
theorem boot4_run (hg : g ≠ 0) (hι : Function.Injective ι) (hι0 : ι V.inputTape = 0) (hιg : ∀ κ, ι κ ≠ g)
    (x w : List Bool) :
    ∃ c : C4 V k, (Paper.psys (l2pV V k ι g)).Reach
        ((l2pV V k ι g).initWith fun i : Fin (k + 1) => if i = 0 then x else if i = g then w else [])
        (3 * w.length + 4) c ∧
      L2PRel V k ι B4 (V.init (withGuess w x)) c := by
  let inp : Fin (k + 1) → List Bool := fun i => if i = 0 then x else if i = g then w else []
  let c₀ : C4 V k := (l2pV V k ι g).initWith inp
  have h0t : ∀ i, c₀.tape i = Paper.inputTape none (some (default, default, false))
      (fun b => some (V.inputSymbol b, default, false)) (inp i) := fun _ => rfl
  -- `go`
  have hr0 := boot4_step (ι := ι) (g := g) (c := c₀) (b := B4.go) rfl
  set c₁ : C4 V k := pnext c₀ (boot4 V k g B4.go c₀.scan) with hc₁
  have h1h : ∀ i, c₁.head i = 1 := by
    intro i
    rw [hc₁, pnext_head (m := Paper.Move.right) rfl (by intro _ h; cases h)]
    rfl
  have h1t : ∀ i, c₁.tape i = c₀.tape i := fun i => pnext_tape_id rfl
  -- `mark`
  have hr1 := boot4_step (ι := ι) (g := g) (c := c₁) (b := B4.mark) rfl
  set c₂ : C4 V k := pnext c₁ (boot4 V k g B4.mark c₁.scan) with hc₂
  have h2h0 : c₂.head 0 = 2 := by
    rw [hc₂, pnext_head (m := Paper.Move.right) (by simp [boot4]) (by intro _ h; cases h), h1h]
    rfl
  have h2h : ∀ i, i ≠ 0 → c₂.head i = 1 := by
    intro i hi
    rw [hc₂, pnext_head (m := Paper.Move.stay) (by simp [boot4, hi]) (by intro _ h; cases h), h1h]
    rfl
  have h2t0 : c₂.tape 0 = ftape (x.map V.inputSymbol) [V.inputSymbol false] := by
    rw [hc₂, pnext_tape (f := fun c => wr true (V.inputSymbol false) (setMark c)) (by simp [boot4]),
      h1t, h1h, h0t]
    have hx : inp 0 = x := by simp [inp]
    rw [hx]
    exact inputTape_mark V.inputSymbol x _ [V.inputSymbol false] (fun a => rfl) le_rfl
  have h2t : ∀ i, i ≠ 0 → c₂.tape i = ftape ((inp i).map V.inputSymbol) [] := by
    intro i hi
    rw [hc₂, pnext_tape (f := setMark) (by simp [boot4, hi]), h1t, h1h, h0t]
    exact inputTape_mark V.inputSymbol (inp i) _ [] (fun a => rfl) (Nat.zero_le _)
  have hinpg : inp g = w := by simp [inp, hg]
  -- `runR`
  obtain ⟨c₃, hr3, hq3, h3hg, h3t, h3o⟩ := runR_loop (ι := ι) (g := g) w w.length c₂ rfl
    (by rw [h2h g hg]; omega) (by rw [h2h g hg]) (by rw [h2t g hg, hinpg])
  -- the copy
  obtain ⟨c₄, hr4, hq4, h4hg, h4tg, h4h0, h4t0, h4o⟩ := copy_loop (ι := ι) hg (x.map V.inputSymbol)
    w.reverse [] c₃ hq3 (by rw [h3hg, List.length_reverse])
    (by rw [h3t, h2t g hg, hinpg, List.reverse_reverse, List.append_nil])
    (by rw [h3o 0 hg.symm, h2h0]; rfl) (by rw [h3t, h2t0]; rfl)
  rw [List.reverse_reverse, List.append_nil] at h4h0 h4t0
  -- the start of the simulation
  have hs4g : c₄.scan g = none := by
    show c₄.tape g (c₄.head g) = none
    rw [h4hg, h4tg, h3t, h2t g hg]
    rfl
  have ho5 : boot4 V k g B4.copyA c₄.scan =
      (Sum.inr (V.initialState, fun κ => decide (κ = V.inputTape)), fun _ => id,
        fun i => if i = 0 then Paper.Move.left else Paper.Move.stay) := by
    simp only [boot4, hs4g, ↓reduceIte]
  have hr5 := boot4_step (ι := ι) (g := g) hq4
  rw [ho5] at hr5
  set c₅ : C4 V k := pnext c₄ (Sum.inr (V.initialState, fun κ => decide (κ = V.inputTape)), fun _ => id,
    fun i => if i = 0 then Paper.Move.left else Paper.Move.stay) with hc₅
  have h5h0 : c₅.head 0 = (negTrack V.inputSymbol w).length := by
    rw [hc₅, pnext_head (m := Paper.Move.left) (by simp) (by
      intro hn
      have : c₄.tape 0 (c₄.head 0) = none := hn
      rw [h4t0, h4h0] at this
      cases this), h4h0]
    rfl
  have h5t : ∀ i, c₅.tape i = c₄.tape i := fun i => pnext_tape_id rfl
  have h5h : ∀ i, i ≠ 0 → c₅.head i = c₄.head i := by
    intro i hi
    rw [hc₅, pnext_head (m := Paper.Move.stay) (by simp [hi]) (by intro _ h; cases h)]
    rfl
  refine ⟨c₅, ?_, fun κ => decide (κ = V.inputTape), rfl, fun κ => ?_⟩
  · have he : 3 * w.length + 4 = 1 + 1 + (w.length + 1) + 2 * w.reverse.length + 1 := by
      rw [List.length_reverse]
      omega
    rw [he]
    exact (((hr0.trans hr1).trans hr3).trans hr4).trans hr5
  · show FR ((V.init (withGuess w x)).tapes κ) (decide (κ = V.inputTape)) (c₅.head (ι κ)) (c₅.tape (ι κ))
    by_cases hκ : κ = V.inputTape
    · subst hκ
      have htp : (V.init (withGuess w x)).tapes V.inputTape =
          Tape.mk₁ ((negTrack V.inputSymbol w).reverse ++ x.map V.inputSymbol) := by
        show (if V.inputTape = V.inputTape then Tape.mk₁ ((withGuess w x).map V.inputSymbol) else Tape.mk₁ []) = _
        simp only [↓reduceIte]
        rw [withGuess_map]
      have hd : decide (V.inputTape = V.inputTape) = true := decide_eq_true rfl
      rw [hι0, h5h0, h5t, h4t0, htp, hd]
      exact FR_mk₁_shift _ _ (by rw [negTrack_length]; omega)
    · have hi0 : ι κ ≠ 0 := fun h => hκ (hι (h.trans hι0.symm))
      have hig : ι κ ≠ g := hιg κ
      have htp : (V.init (withGuess w x)).tapes κ = Tape.mk₁ [] := by
        show (if κ = V.inputTape then Tape.mk₁ ((withGuess w x).map V.inputSymbol) else Tape.mk₁ []) = _
        simp only [hκ, ↓reduceIte]
      have hd : decide (κ = V.inputTape) = false := decide_eq_false hκ
      have hinp : inp (ι κ) = [] := by simp [inp, hi0, hig]
      rw [h5h _ hi0, h5t, (h4o _ hi0 hig).1, (h4o _ hi0 hig).2, h3o _ hig, h3t, h2h _ hi0, h2t _ hi0, htp, hd,
        hinp]
      exact FR_mk₁ _

end

end StandardMTBridge
