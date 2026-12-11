import StandardMTBridge.Sys
import StandardMTBridge.PaperModel
import StandardMTBridge.PaperSys
import StandardMTBridge.LeanSys
import StandardMTBridge.PaperToLean
import StandardMTBridge.LeanToPaper
import StandardMTBridge.Boot
import StandardMTBridge.DeterministicBridge
import StandardMTBridge.NondeterministicBridge
import StandardMTBridge.PairToPrefix
import StandardMTBridge.PrefixToPair
import StandardMTBridge.Guard
import StandardMTBridge.VerifierBridge

/-!
# Standard-model bridge: the closed statements of `C1Challenge` on textbook one-way endmarked machines

`StandardMTBridge.Paper` is the manuscript's model (one-way tapes with a left endmarker, head coordinates in `ℕ`,
clock `C max(f(n), 1)`, guess budget `⌊2 log₂ max(n, 2)⌋`, verifiers with the guess on a second tape). The classes

  `DTIME(f)`, `NTIME(f)`, `⊕TIME(f)`, `UTIME(f)`, `NTIME[n; ⌊2 log n⌋]`, `coNTIME[n; ⌊2 log n⌋]`

are the same in `Paper` and in `C1Challenge` (`dtime_iff`, `ntime_iff`, `parity_iff`, `utime_iff`, `limited_iff`,
`coLimited_iff`), the first four for every clock that dominates linear time (`AdmitsLinearSetup`). The clocks `n` and
`n (log₂ n)^σ`, `σ > 0`, do (`admitsLinearSetup_id`, `admitsLinearSetup_nlog`).

Hence each closed statement of `C1Challenge` is equivalent to the same statement about `Paper`, with the same
exponent `σ` and the same language `L` (`c1_body_iff`, …). The theorems `paper_*_of_lean` take the closed statement
of `C1Challenge` as hypothesis: its proof (`P1Final.*_closed`) lives in the release build, whose third-party sources
this library does not import. A `run_meta` check below confirms that the hypotheses are, as terms, the types of
`C1Challenge.c1`, `c1_ntime`, `c1u`, `c1u_utime`.
-/

namespace StandardMTBridge

open C1Challenge

/-! ## The two clocks of the theorems admit linear set-up -/

theorem admitsLinearSetup_id : AdmitsLinearSetup (fun n : ℕ => (n : ℝ)) :=
  ⟨fun n => Nat.cast_nonneg n, 1, one_pos, fun n => by rw [one_mul]⟩

theorem admitsLinearSetup_nlog {σ : ℝ} (hσ : 0 < σ) :
    AdmitsLinearSetup (fun n : ℕ => (n : ℝ) * Real.logb 2 n ^ σ) := by
  have hlog : ∀ n : ℕ, 0 ≤ Real.logb 2 (n : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)
  have hf0 : ∀ n : ℕ, 0 ≤ (n : ℝ) * Real.logb 2 n ^ σ := fun n =>
    mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (hlog n) σ)
  refine ⟨hf0, 2, by norm_num, fun n => ?_⟩
  rcases Nat.lt_or_ge n 2 with h | h
  · have h1 : (n : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 h
    have := hf0 n
    linarith
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    have h1 : 1 ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
      simpa using h2
    have h3 : 1 ≤ Real.logb 2 (n : ℝ) ^ σ := Real.one_le_rpow h1 hσ.le
    have h4 : (n : ℝ) ≤ n * Real.logb 2 n ^ σ := le_mul_of_one_le_right (Nat.cast_nonneg n) h3
    linarith

/-! ## The bodies of the closed statements, for a fixed exponent and a fixed language -/

/-- `C1Challenge.c1`. -/
theorem c1_body_iff {σ : ℝ} (hσ : 0 < σ) (L : List Bool → Bool) :
    (Paper.NTIMELinLog L ∧ ¬ Paper.DTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) ↔
      (NTIMELinLog L ∧ ¬ DTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) := by
  rw [limited_iff, dtime_iff L (admitsLinearSetup_nlog hσ)]

/-- `C1Challenge.c1_ntime`. -/
theorem c1_ntime_body_iff {σ : ℝ} (hσ : 0 < σ) (L : List Bool → Bool) :
    (Paper.NTIMELinLog L ∧ Paper.NTIMEIn L (fun n => (n : ℝ)) ∧
        ¬ Paper.DTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) ↔
      (NTIMELinLog L ∧ NTIMEIn L (fun n => (n : ℝ)) ∧
        ¬ DTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) := by
  rw [limited_iff, ntime_iff L admitsLinearSetup_id, dtime_iff L (admitsLinearSetup_nlog hσ)]

/-- `C1Challenge.c1u`. -/
theorem c1u_body_iff {σ : ℝ} (hσ : 0 < σ) (L : List Bool → Bool) :
    (Paper.coNTIMELinLog L ∧
        ¬ (Paper.NTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) ∧
          Paper.ParTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ))) ↔
      (coNTIMELinLog L ∧
        ¬ (NTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) ∧
          ParTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ))) := by
  rw [coLimited_iff, ntime_iff L (admitsLinearSetup_nlog hσ), parity_iff L (admitsLinearSetup_nlog hσ)]

/-- `C1Challenge.c1u_utime`. -/
theorem c1u_utime_body_iff {σ : ℝ} (hσ : 0 < σ) (L : List Bool → Bool) :
    (Paper.coNTIMELinLog L ∧
        ¬ (Paper.NTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) ∧
          Paper.ParTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) ∧
        ¬ Paper.UTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) ↔
      (coNTIMELinLog L ∧
        ¬ (NTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) ∧
          ParTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) ∧
        ¬ UTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) := by
  rw [coLimited_iff, ntime_iff L (admitsLinearSetup_nlog hσ), parity_iff L (admitsLinearSetup_nlog hσ),
    utime_iff L (admitsLinearSetup_nlog hσ)]

/-! ## The closed statements -/

/-- **`C1Challenge.c1` on textbook machines**: the hypothesis is the closed statement `C1Challenge.c1`; the
conclusion is the same statement in the textbook model, with the same `σ` and the same language. -/
theorem paper_c1_of_lean
    (h : ∃ σ : ℝ, 0 < σ ∧ ∃ L : List Bool → Bool,
      NTIMELinLog L ∧ ¬ DTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ L : List Bool → Bool,
      Paper.NTIMELinLog L ∧ ¬ Paper.DTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) := by
  obtain ⟨σ, hσ, L, hL⟩ := h
  exact ⟨σ, hσ, L, (c1_body_iff hσ L).2 hL⟩

/-- **`C1Challenge.c1_ntime` on textbook machines** (the manuscript's main theorem, both sentences). -/
theorem paper_c1_ntime_of_lean
    (h : ∃ σ : ℝ, 0 < σ ∧ ∃ L : List Bool → Bool,
      NTIMELinLog L ∧ NTIMEIn L (fun n => (n : ℝ)) ∧
        ¬ DTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ L : List Bool → Bool,
      Paper.NTIMELinLog L ∧ Paper.NTIMEIn L (fun n => (n : ℝ)) ∧
        ¬ Paper.DTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) := by
  obtain ⟨σ, hσ, L, hL⟩ := h
  exact ⟨σ, hσ, L, (c1_ntime_body_iff hσ L).2 hL⟩

/-- **`C1Challenge.c1u` on textbook machines.** -/
theorem paper_c1u_of_lean
    (h : ∃ σ : ℝ, 0 < σ ∧ ∃ L : List Bool → Bool, coNTIMELinLog L ∧
      ¬ (NTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) ∧
        ParTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ))) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ L : List Bool → Bool, Paper.coNTIMELinLog L ∧
      ¬ (Paper.NTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) ∧
        Paper.ParTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) := by
  obtain ⟨σ, hσ, L, hL⟩ := h
  exact ⟨σ, hσ, L, (c1u_body_iff hσ L).2 hL⟩

/-- **`C1Challenge.c1u_utime` on textbook machines** (Theorem "Uplus", both sentences). -/
theorem paper_utime_of_lean
    (h : ∃ σ : ℝ, 0 < σ ∧ ∃ L : List Bool → Bool, coNTIMELinLog L ∧
      ¬ (NTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) ∧
        ParTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) ∧
      ¬ UTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ L : List Bool → Bool, Paper.coNTIMELinLog L ∧
      ¬ (Paper.NTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) ∧
        Paper.ParTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) ∧
      ¬ Paper.UTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) := by
  obtain ⟨σ, hσ, L, hL⟩ := h
  exact ⟨σ, hσ, L, (c1u_utime_body_iff hσ L).2 hL⟩

/-! ## The converses: nothing is lost -/

theorem lean_c1_ntime_of_paper
    (h : ∃ σ : ℝ, 0 < σ ∧ ∃ L : List Bool → Bool,
      Paper.NTIMELinLog L ∧ Paper.NTIMEIn L (fun n => (n : ℝ)) ∧
        ¬ Paper.DTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ L : List Bool → Bool,
      NTIMELinLog L ∧ NTIMEIn L (fun n => (n : ℝ)) ∧
        ¬ DTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) := by
  obtain ⟨σ, hσ, L, hL⟩ := h
  exact ⟨σ, hσ, L, (c1_ntime_body_iff hσ L).1 hL⟩

theorem lean_utime_of_paper
    (h : ∃ σ : ℝ, 0 < σ ∧ ∃ L : List Bool → Bool, Paper.coNTIMELinLog L ∧
      ¬ (Paper.NTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) ∧
        Paper.ParTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) ∧
      ¬ Paper.UTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ L : List Bool → Bool, coNTIMELinLog L ∧
      ¬ (NTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) ∧
        ParTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ)) ∧
      ¬ UTIMEIn L (fun n => (n : ℝ) * Real.logb 2 n ^ σ) := by
  obtain ⟨σ, hσ, L, hL⟩ := h
  exact ⟨σ, hσ, L, (c1u_utime_body_iff hσ L).1 hL⟩

end StandardMTBridge

/-! ## Checks -/

-- The hypothesis of each `paper_*_of_lean` is, as a term, the type of the corresponding closed statement of
-- `C1Challenge` (whose proofs are `P1Final.c1_closed`, `c1_ntime_closed`, `c1u_closed`, `c1u_utime_closed`).
open Lean in
run_meta do
  let env ← getEnv
  for (target, bridge) in [(``C1Challenge.c1, ``StandardMTBridge.paper_c1_of_lean),
      (``C1Challenge.c1_ntime, ``StandardMTBridge.paper_c1_ntime_of_lean),
      (``C1Challenge.c1u, ``StandardMTBridge.paper_c1u_of_lean),
      (``C1Challenge.c1u_utime, ``StandardMTBridge.paper_utime_of_lean)] do
    let some x := env.find? target | throwError "{target} not found"
    let some y := env.find? bridge | throwError "{bridge} not found"
    unless y.type.isForall && y.type.bindingDomain! == x.type do
      throwError "the hypothesis of {bridge} is not the type of {target}"
    logInfo m!"the hypothesis of {bridge} is exactly the type of {target} (as terms)"

-- Every main theorem depends on the three standard axioms only (the build fails otherwise).
open Lean in
run_meta do
  for n in [``StandardMTBridge.paperD_to_lean, ``StandardMTBridge.leanD_to_paper,
      ``StandardMTBridge.paperN_to_lean, ``StandardMTBridge.leanN_to_paper,
      ``StandardMTBridge.prefixVerifier_to_pair, ``StandardMTBridge.pairVerifier_to_prefix,
      ``StandardMTBridge.dtime_iff, ``StandardMTBridge.ntime_iff, ``StandardMTBridge.parity_iff,
      ``StandardMTBridge.utime_iff, ``StandardMTBridge.limited_iff, ``StandardMTBridge.coLimited_iff,
      ``StandardMTBridge.c1_body_iff, ``StandardMTBridge.c1_ntime_body_iff, ``StandardMTBridge.c1u_body_iff,
      ``StandardMTBridge.c1u_utime_body_iff, ``StandardMTBridge.paper_c1_of_lean,
      ``StandardMTBridge.paper_c1_ntime_of_lean, ``StandardMTBridge.paper_c1u_of_lean,
      ``StandardMTBridge.paper_utime_of_lean, ``StandardMTBridge.lean_c1_ntime_of_paper,
      ``StandardMTBridge.lean_utime_of_paper] do
    for a in (← collectAxioms n) do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwError "{n} depends on the axiom {a}"

#print axioms StandardMTBridge.paperD_to_lean
#print axioms StandardMTBridge.leanD_to_paper
#print axioms StandardMTBridge.paperN_to_lean
#print axioms StandardMTBridge.leanN_to_paper
#print axioms StandardMTBridge.prefixVerifier_to_pair
#print axioms StandardMTBridge.pairVerifier_to_prefix
#print axioms StandardMTBridge.dtime_iff
#print axioms StandardMTBridge.ntime_iff
#print axioms StandardMTBridge.parity_iff
#print axioms StandardMTBridge.utime_iff
#print axioms StandardMTBridge.limited_iff
#print axioms StandardMTBridge.coLimited_iff
#print axioms StandardMTBridge.paper_c1_of_lean
#print axioms StandardMTBridge.paper_c1_ntime_of_lean
#print axioms StandardMTBridge.paper_c1u_of_lean
#print axioms StandardMTBridge.paper_utime_of_lean
#print axioms StandardMTBridge.lean_c1_ntime_of_paper
#print axioms StandardMTBridge.lean_utime_of_paper
