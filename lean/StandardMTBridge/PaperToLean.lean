import StandardMTBridge.PaperSys
import StandardMTBridge.LeanSys

/-!
# Compiler: textbook one-way endmarked machine → two-way `C1Challenge` machine

`p2l M Boot b₀ boot` is the two-way machine with the tapes and the alphabet of `M` (blank = `default`) whose states are
`Boot ⊕ M.Q`. In a state of `M` it copies the transition table of `M`, one transition value for each transition value.
The states `Boot` carry a deterministic set-up program `boot` that is run first.

`p2lBisim`: a configuration `c` of `M` and a configuration `d` of the compiled machine are related when `d` is in the
state of `c` and every two-way tape of `d` shows the one-way tape of `c` with the head on the same cell (`TR`); cells to
the left of the endmarker are not constrained, and the legal-transition convention of `M` prevents access to them.
The simulation is step for step and the transition values correspond one to one.
-/

namespace StandardMTBridge

open C1Challenge Turing

/-- The head move of the two-way machine for a move of the one-way machine. -/
def mv : Paper.Move → HeadMove
  | .left => .left
  | .stay => .stay
  | .right => .right

theorem mv_injective : Function.Injective mv := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

theorem mv_shift (m : Paper.Move) (h : ℕ) (hm : m = Paper.Move.left → 1 ≤ h) :
    ((m.apply h : ℕ) : ℤ) = h + HeadMove.shift (mv m) := by
  cases m
  · have := hm rfl
    show ((h - 1 : ℕ) : ℤ) = h + (-1)
    omega
  · show (h : ℤ) = h + 0
    omega
  · show ((h + 1 : ℕ) : ℤ) = h + 1
    omega

/-- The blank of a textbook machine as the `default` symbol of the two-way tapes. -/
@[reducible] def blankInhabited (M : Paper.NTM) : Inhabited M.Γ := ⟨M.blank⟩

attribute [local instance] blankInhabited

section

variable (M : Paper.NTM) (Boot : Type) [Fintype Boot] (b₀ : Boot)
  (boot : Boot → (Fin (M.k + 1) → M.Γ) →
    (Boot ⊕ M.Q) × (Fin (M.k + 1) → M.Γ) × (Fin (M.k + 1) → HeadMove))

/-- The compiled two-way machine: the set-up program `boot` on the states `Boot`, then the table of `M`. -/
def p2l : NMachine where
  K := Fin (M.k + 1)
  inputTape := 0
  Γ := M.Γ
  alphabetInhabited := blankInhabited M
  Q := Boot ⊕ M.Q
  initialState := Sum.inl b₀
  inputSymbol := M.bit
  input_injective := M.bit_injective
  input_ne_blank := M.bit_ne_blank
  code := fun q s =>
    match q with
    | Sum.inl b => [boot b s]
    | Sum.inr q => (M.δ q s).map fun o => (Sum.inr o.1, o.2.1, fun i => mv (o.2.2 i))
  accept := fun q =>
    match q with
    | Sum.inl _ => false
    | Sum.inr q => M.accept q

/-- The translation of a transition value. -/
def p2lLabel (o : M.Q × (Fin (M.k + 1) → M.Γ) × (Fin (M.k + 1) → Paper.Move)) :
    (Boot ⊕ M.Q) × (Fin (M.k + 1) → M.Γ) × (Fin (M.k + 1) → HeadMove) :=
  (Sum.inr o.1, o.2.1, fun i => mv (o.2.2 i))

omit [Fintype Boot] in
theorem p2lLabel_injective : Function.Injective (p2lLabel M Boot) := by
  rintro ⟨q₁, w₁, m₁⟩ ⟨q₂, w₂, m₂⟩ h
  have h1 : (Sum.inr q₁ : Boot ⊕ M.Q) = Sum.inr q₂ := congrArg Prod.fst h
  have h2 : w₁ = w₂ := congrArg (fun o => o.2.1) h
  have h3 : (fun i => mv (m₁ i)) = fun i => mv (m₂ i) := congrArg (fun o => o.2.2) h
  have h4 : m₁ = m₂ := funext fun i => mv_injective (congrFun h3 i)
  rw [Sum.inr.inj h1, h2, h4]

/-- The relation of the simulation. -/
def P2LRel (c : M.Conf) (d : Cfg (Fin (M.k + 1)) M.Γ (Boot ⊕ M.Q)) : Prop :=
  d.q = Sum.inr c.q ∧ (∀ i, c.tape i 0 = M.marker) ∧
    ∀ i, TR (d.tapes i) (c.head i) (c.tape i)

theorem p2l_scanned {c : M.Conf} {d : Cfg (Fin (M.k + 1)) M.Γ (Boot ⊕ M.Q)}
    (hR : P2LRel M Boot c d) : (p2l M Boot b₀ boot).scanned d = c.scan := by
  funext i
  exact (hR.2.2 i).head

/-- The step-for-step simulation with one-to-one transition values. -/
def p2lBisim : Bisim (Paper.psys M) (lsys (p2l M Boot b₀ boot)) where
  R := P2LRel M Boot
  φ := fun _ _ o => p2lLabel M Boot o
  fwd_en := by
    intro c d o hR ho
    show _ ∈ (p2l M Boot b₀ boot).code d.q ((p2l M Boot b₀ boot).scanned d)
    rw [p2l_scanned M Boot b₀ boot hR, hR.1]
    exact List.mem_map_of_mem (f := p2lLabel M Boot) ho
  fwd_R := by
    intro c d o hR ho
    refine ⟨rfl, Paper.NTM.step_marker M hR.2.1 ⟨o, ho, rfl⟩, fun i => ?_⟩
    have hleft : o.2.2 i = Paper.Move.left → 1 ≤ c.head i := by
      intro hl
      by_contra h0
      have h0' : c.head i = 0 := by omega
      have hs : c.scan i = M.marker := by
        show c.tape i (c.head i) = M.marker
        rw [h0']
        exact hR.2.1 i
      exact (M.legal _ _ o ho i).2 hs hl
    exact (hR.2.2 i).step (o.2.1 i) (mv (o.2.2 i)) _ (mv_shift (o.2.2 i) (c.head i) hleft)
  bwd := by
    intro c d l' hR hl'
    have h : l' ∈ (p2l M Boot b₀ boot).code d.q ((p2l M Boot b₀ boot).scanned d) := hl'
    rw [p2l_scanned M Boot b₀ boot hR, hR.1] at h
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
    exact ⟨o, ho, rfl⟩
  inj := by
    intro c d l₁ l₂ _ _ _ he
    exact p2lLabel_injective M Boot he

theorem p2l_acc {c : M.Conf} {d : Cfg (Fin (M.k + 1)) M.Γ (Boot ⊕ M.Q)} (hR : P2LRel M Boot c d) :
    (p2l M Boot b₀ boot).accept d.q = M.accept c.q := by
  rw [hR.1]
  rfl

/-- In a set-up state exactly one transition value is enabled. -/
theorem p2l_boot_en {d : Cfg (Fin (M.k + 1)) M.Γ (Boot ⊕ M.Q)} {b : Boot} (hq : d.q = Sum.inl b)
    (l : (Boot ⊕ M.Q) × (Fin (M.k + 1) → M.Γ) × (Fin (M.k + 1) → HeadMove)) :
    (lsys (p2l M Boot b₀ boot)).en d l ↔ l = boot b ((p2l M Boot b₀ boot).scanned d) := by
  show l ∈ (p2l M Boot b₀ boot).code d.q ((p2l M Boot b₀ boot).scanned d) ↔ _
  rw [hq]
  exact List.mem_singleton

theorem p2l_code_length (hM : ∀ q s, (M.δ q s).length ≤ 1) (q : Boot ⊕ M.Q) (s : Fin (M.k + 1) → M.Γ) :
    ((p2l M Boot b₀ boot).code q s).length ≤ 1 := by
  cases q with
  | inl b => exact le_rfl
  | inr q =>
    exact le_of_eq_of_le (List.length_map (as := M.δ q s) (p2lLabel M Boot)) (hM q s)

end

end StandardMTBridge
