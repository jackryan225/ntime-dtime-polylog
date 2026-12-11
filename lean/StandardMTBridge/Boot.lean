import StandardMTBridge.PaperToLean
import StandardMTBridge.LeanToPaper

/-!
# The set-up phases of the plain compilers, and the arithmetic of the clocks

* `bootA`: two-way set-up for a one-way source. Every head steps left and writes the endmarker there (two forced
  steps). The input stays in place, so the set-up has constant cost.
* `bootB`: one-way set-up for a two-way source. Every head steps right onto physical cell `1` and marks it (two forced
  steps). The input symbols are their own folded encoding (`bit b = (inputSymbol b, default, unmarked)`), so no pass
  over the input is needed.
* `AdmitsLinearSetup`, `clock_le_lean`, `clock_le_paper`: a clock that dominates linear time absorbs the overhead
  `a (t + n + 1)`; the manuscript's `C max(f, 1)` and the release's `C (f + 1)` are within a factor `2` of each other.
-/

namespace StandardMTBridge

open C1Challenge Turing

attribute [local instance] blankInhabited

/-! ## One-way source, two-way target -/

/-- The set-up program: step left, then write the endmarker. -/
def bootA (M : Paper.NTM) : Bool → (Fin (M.k + 1) → M.Γ) →
    (Bool ⊕ M.Q) × (Fin (M.k + 1) → M.Γ) × (Fin (M.k + 1) → HeadMove)
  | false, s => (Sum.inl true, s, fun _ => HeadMove.left)
  | true, _ => (Sum.inr M.start, fun _ => M.marker, fun _ => HeadMove.stay)

/-- The plain compiled two-way machine. -/
abbrev p2lPlain (M : Paper.NTM) : NMachine := p2l M Bool false (bootA M)

theorem TR.mk₁_shift {Γ : Type} [Inhabited Γ] (bit : Bool → Γ) (u : List Bool) :
    TR (Tape.mk₁ (u.map bit)) 1 (Paper.inputTape default default bit u) := by
  intro n
  cases n with
  | zero => exact nth_mk₁_neg _ 0
  | succ m =>
    have he : (((m + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (m : ℤ) := by push_cast; ring
    rw [he]
    exact nth_mk₁_nat _ m

/-- After the two forced set-up steps the compiled machine is in a configuration related to the initial
configuration of the source. -/
theorem p2l_plain_boot (M : Paper.NTM) (inp : Fin (M.k + 1) → List Bool)
    (d₀ : Cfg (Fin (M.k + 1)) M.Γ (Bool ⊕ M.Q)) (hq : d₀.q = Sum.inl false)
    (ht : ∀ i, d₀.tapes i = Tape.mk₁ ((inp i).map M.bit)) :
    ∃ d₂, (lsys (p2lPlain M)).DetReach d₀ 2 d₂ ∧ P2LRel M Bool (M.initWith inp) d₂ := by
  let V := p2lPlain M
  let d₁ : Cfg (Fin (M.k + 1)) M.Γ (Bool ⊕ M.Q) := V.apply d₀ (bootA M false (V.scanned d₀))
  let d₂ : Cfg (Fin (M.k + 1)) M.Γ (Bool ⊕ M.Q) := V.apply d₁ (bootA M true (V.scanned d₁))
  refine ⟨d₂, ⟨_, p2l_boot_en M Bool false (bootA M) hq, _,
    p2l_boot_en M Bool false (bootA M) (d := d₁) (b := true) rfl, rfl⟩, rfl, M.initWith_marker inp, fun i => ?_⟩
  have h0 : TR (d₀.tapes i) 1 (Paper.inputTape M.blank M.blank M.bit (inp i)) := by
    rw [ht i]
    exact TR.mk₁_shift M.bit (inp i)
  have h1 : TR (d₁.tapes i) 0 (Paper.inputTape M.blank M.blank M.bit (inp i)) := by
    have := h0.step (V.scanned d₀ i) HeadMove.left 0 (by simp [HeadMove.shift])
    refine this.congr fun n => ?_
    have hs : V.scanned d₀ i = Paper.inputTape M.blank M.blank M.bit (inp i) 1 := h0.head
    rw [hs, Function.update_eq_self]
  have h2 := h1.step M.marker HeadMove.stay 0 (by simp [HeadMove.shift])
  refine h2.congr fun n => ?_
  cases n with
  | zero => rfl
  | succ m => rfl

theorem p2l_init_tapes (M : Paper.NTM) (Boot : Type) [Fintype Boot] (b₀ : Boot)
    (boot : Boot → (Fin (M.k + 1) → M.Γ) →
      (Boot ⊕ M.Q) × (Fin (M.k + 1) → M.Γ) × (Fin (M.k + 1) → HeadMove)) (z : List Bool)
    (i : Fin (M.k + 1)) :
    ((p2l M Boot b₀ boot).init z).tapes i = Tape.mk₁ ((if i = 0 then z else []).map M.bit) := by
  show (if i = 0 then Tape.mk₁ (z.map M.bit) else Tape.mk₁ []) = _
  split_ifs <;> rfl

/-! ## Two-way source, one-way target -/

/-- Set the mark of a cell. -/
def setMark {Γ : Type} (x : FCell Γ) : FCell Γ := (x.1, x.2.1, true)

/-- A folded tape: the endmarker, then the pairs of the letters of `pos` and `neg`, cell `1` marked. -/
def ftape {Γ : Type} [Inhabited Γ] (pos neg : List Γ) : ℕ → Option (FCell Γ)
  | 0 => none
  | j + 1 => some (pos.getD j default, neg.getD j default, decide (j = 0))

theorem inputTape_l2p {Γ : Type} [Inhabited Γ] (sym : Bool → Γ) (u : List Bool) (j : ℕ) :
    Paper.inputTape (none : Option (FCell Γ)) (some (default, default, false))
      (fun b => some (sym b, default, false)) u (j + 1) = some ((u.map sym).getD j default, default, false) := by
  show (u.map fun b => (some (sym b, default, false) : Option (FCell Γ))).getD j _ = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
  cases u[j]? <;> rfl

/-- The first two set-up steps on the one-way side: every head steps right onto cell `1` and marks it. -/
theorem goMark {Γ Q : Type} [Inhabited Γ] {k : ℕ} (sym : Bool → Γ)
    (c : Paper.Cfg k (Option (FCell Γ)) Q (some (default, default, false))) (inp : Fin (k + 1) → List Bool)
    (hh : c.head = fun _ => 0)
    (ht : c.tape = fun i => Paper.inputTape none (some (default, default, false))
      (fun b => some (sym b, default, false)) (inp i)) (q₁ q₂ : Q) :
    let c₁ := c.apply (wrap c.scan (q₁, fun _ => id, fun _ => Paper.Move.right))
    let c₂ := c₁.apply (wrap c₁.scan (q₂, fun _ => setMark, fun _ => Paper.Move.stay))
    c₂.q = q₂ ∧ c₂.head = (fun _ => 1) ∧ c₂.tape = fun i => ftape ((inp i).map sym) [] := by
  intro c₁ c₂
  have h1h : c₁.head = fun _ => 1 := by
    funext i
    show ((wrap c.scan (q₁, fun _ => id, fun _ => Paper.Move.right)).2.2 i).apply (c.head i) = 1
    rw [wrap_move (by intro _ h; cases h), hh]
    rfl
  have h1t : c₁.tape = c.tape := by
    funext i
    show Function.update (c.tape i) (c.head i) ((c.scan i).map id) = c.tape i
    have hid : (c.scan i).map id = c.scan i := by cases c.scan i <;> rfl
    rw [hid]
    exact Function.update_eq_self _ _
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    show ((wrap c₁.scan (q₂, fun _ => setMark, fun _ => Paper.Move.stay)).2.2 i).apply (c₁.head i) = 1
    rw [wrap_move (by intro _ h; cases h), h1h]
    rfl
  · funext i
    have hs : c₁.scan i = c.tape i 1 := by
      show c₁.tape i (c₁.head i) = _
      rw [h1h, h1t]
    have h1 : c₁.head i = 1 := congrFun h1h i
    have h2 : c₁.tape i = c.tape i := congrFun h1t i
    have h3 : c.tape i = Paper.inputTape none (some (default, default, false))
        (fun b => some (sym b, default, false)) (inp i) := congrFun ht i
    show Function.update (c₁.tape i) (c₁.head i) ((c₁.scan i).map setMark) = _
    rw [hs, h1, h2, h3]
    funext n
    cases n with
    | zero => rfl
    | succ j =>
      by_cases hj : j = 0
      · subst hj
        rw [Function.update_self, inputTape_l2p]
        simp [ftape, setMark]
      · rw [Function.update_of_ne (by omega), inputTape_l2p]
        simp [ftape, hj]

theorem FR_mk₁ {Γ : Type} [Inhabited Γ] (l : List Γ) : FR (Tape.mk₁ l) false 1 (ftape l []) := by
  refine ⟨le_rfl, fun j => ?_⟩
  have e1 : (j : ℤ) - fpos false 1 = (j : ℤ) := by simp [fpos]
  have e2 : -1 - (j : ℤ) - fpos false 1 = Int.negSucc j := by simp [fpos, Int.negSucc_eq]; ring
  rw [e1, e2, nth_mk₁_nat, nth_mk₁_neg]
  simp [ftape]

/-- The set-up program: step right, then mark the first cell. -/
def bootB (V : NMachine) (k : ℕ) : Bool → (Fin (k + 1) → Option (FCell V.Γ)) →
    L2PQ V Bool × (Fin (k + 1) → FCell V.Γ → FCell V.Γ) × (Fin (k + 1) → Paper.Move)
  | false, _ => (Sum.inl true, fun _ => id, fun _ => Paper.Move.right)
  | true, _ => (Sum.inr (V.initialState, fun _ => false), fun _ => setMark, fun _ => Paper.Move.stay)

/-- The plain compiled one-way machine. -/
noncomputable abbrev l2pPlain (V : NMachine) (k : ℕ) (ι : V.K → Fin (k + 1)) : Paper.NTM :=
  l2p V k ι Bool false (bootB V k)

theorem lean_init_tapes (V : NMachine) {k : ℕ} {ι : V.K → Fin (k + 1)} (hι : Function.Injective ι)
    (hι0 : ι V.inputTape = 0) (x : List Bool) (κ : V.K) :
    (V.init x).tapes κ = Tape.mk₁ ((if ι κ = 0 then x else []).map V.inputSymbol) := by
  show (if κ = V.inputTape then Tape.mk₁ (x.map V.inputSymbol) else Tape.mk₁ []) = _
  by_cases hκ : κ = V.inputTape
  · subst hκ
    simp [hι0]
  · have : ι κ ≠ 0 := fun h => hκ (hι (h.trans hι0.symm))
    simp [hκ, this]

/-- After the two forced set-up steps the compiled machine is in a configuration related to the initial
configuration of the source. -/
theorem l2p_plain_boot (V : NMachine) (k : ℕ) (ι : V.K → Fin (k + 1)) (hι : Function.Injective ι)
    (hι0 : ι V.inputTape = 0) (x : List Bool) :
    ∃ c₂, (Paper.psys (l2pPlain V k ι)).DetReach ((l2pPlain V k ι).init x) 2 c₂ ∧
      L2PRel V k ι Bool (V.init x) c₂ := by
  let P := l2pPlain V k ι
  let c₀ : L2PConf V k Bool := P.init x
  let c₁ : L2PConf V k Bool := c₀.apply (wrap c₀.scan (bootB V k false c₀.scan))
  let c₂ : L2PConf V k Bool := c₁.apply (wrap c₁.scan (bootB V k true c₁.scan))
  obtain ⟨-, h2h, h2t⟩ := goMark V.inputSymbol c₀ (fun i => if i = 0 then x else []) rfl rfl
    (Sum.inl true) (Sum.inr (V.initialState, fun _ => false))
  have h2h' : c₂.head = fun _ => 1 := h2h
  have h2t' : c₂.tape = fun i => ftape ((if i = 0 then x else []).map V.inputSymbol) [] := h2t
  refine ⟨c₂, ⟨_, l2p_boot_en V k ι Bool false (bootB V k) (c := c₀) (b := false) rfl, _,
    l2p_boot_en V k ι Bool false (bootB V k) (c := c₁) (b := true) rfl, rfl⟩,
    fun _ => false, rfl, fun κ => ?_⟩
  rw [h2h', h2t', lean_init_tapes V hι hι0 x κ]
  exact FR_mk₁ _

/-- The tapes of a machine can be numbered `0, …, m` with the input tape first. -/
theorem exists_tapeEquiv (K : Type) [Fintype K] [DecidableEq K] (κ₀ : K) :
    ∃ (m : ℕ) (e : K ≃ Fin (m + 1)), e κ₀ = 0 := by
  have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.2 ⟨κ₀⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card K = m + 1 := ⟨Fintype.card K - 1, by omega⟩
  let e₀ : K ≃ Fin (m + 1) := (Fintype.equivFin K).trans (finCongr hm)
  exact ⟨m, e₀.trans (Equiv.swap (e₀ κ₀) 0), by simp⟩

/-! ## Clocks -/

/-- The clock `f` is nonnegative and dominates linear time: `n + 1 ≤ K (f n + 1)`. -/
def AdmitsLinearSetup (f : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ f n) ∧ ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, (n : ℝ) + 1 ≤ K * (f n + 1)

theorem clock_cast (a n T : ℕ) : ((clock a n T : ℕ) : ℝ) = a * ((T : ℝ) + n + 1) := by
  unfold clock
  push_cast
  ring

/-- From the manuscript's clock `C max(f, 1)` to the release's clock `C' (f + 1)`. -/
theorem clock_le_lean {f : ℕ → ℝ} {K : ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hKf : ∀ n : ℕ, (n : ℝ) + 1 ≤ K * (f n + 1)) (a n T : ℕ) (C : ℝ)
    (hT : (T : ℝ) ≤ C * max (f n) 1) :
    ((clock a n T : ℕ) : ℝ) ≤ (a * (max C 0 + K)) * (f n + 1) := by
  have hf := hf0 n
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hm1 : max (f n) 1 ≤ f n + 1 := max_le (by linarith) (by linarith)
  have hm0 : 0 ≤ max (f n) 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (T : ℝ) ≤ max C 0 * (f n + 1) :=
    calc (T : ℝ) ≤ C * max (f n) 1 := hT
      _ ≤ max C 0 * max (f n) 1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hm0
      _ ≤ max C 0 * (f n + 1) := mul_le_mul_of_nonneg_left hm1 hC0
  have h2 := hKf n
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rw [clock_cast]
  calc (a : ℝ) * ((T : ℝ) + n + 1) ≤ a * ((max C 0 + K) * (f n + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) ha
    _ = (a * (max C 0 + K)) * (f n + 1) := by ring

/-- From the release's clock `C (f + 1)` to the manuscript's clock `C' max(f, 1)`. -/
theorem clock_le_paper {f : ℕ → ℝ} {K : ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hKf : ∀ n : ℕ, (n : ℝ) + 1 ≤ K * (f n + 1)) (a n T : ℕ) (C : ℝ)
    (hT : (T : ℝ) ≤ C * (f n + 1)) :
    ((clock a n T : ℕ) : ℝ) ≤ (2 * a * (max C 0 + K)) * max (f n) 1 := by
  have hf := hf0 n
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hf1 : 0 ≤ f n + 1 := by linarith
  have hK0 : 0 ≤ K := by
    by_contra hK
    have := hKf 0
    have h3 : K * (f 0 + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hf0 0])
    simp at this
    linarith
  have hm : f n + 1 ≤ 2 * max (f n) 1 := by
    have h1 : f n ≤ max (f n) 1 := le_max_left _ _
    have h2 : (1 : ℝ) ≤ max (f n) 1 := le_max_right _ _
    linarith
  have h1 : (T : ℝ) ≤ max C 0 * (f n + 1) :=
    le_trans hT (mul_le_mul_of_nonneg_right (le_max_left _ _) hf1)
  have h2 := hKf n
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hCK : 0 ≤ max C 0 + K := by linarith
  rw [clock_cast]
  calc (a : ℝ) * ((T : ℝ) + n + 1) ≤ a * ((max C 0 + K) * (f n + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) ha
    _ ≤ a * ((max C 0 + K) * (2 * max (f n) 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hCK) ha
    _ = (2 * a * (max C 0 + K)) * max (f n) 1 := by ring

end StandardMTBridge
