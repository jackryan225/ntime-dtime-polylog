import StandardMTBridge.Boot

/-!
# Nondeterministic and counting-preserving simulations in both directions

* `paperN_to_lean`, `leanN_to_paper`: each compiler gives BOTH an exact bijection between the accepting computations
  (histories with absolute head positions on the textbook side, sequences of transition values on the `C1Challenge`
  side) AND the preservation of the all-branch clock within `clock a |x| t = a (t + |x| + 1)`.
  An initially halted source is handled: the compiled machine still makes its two forced set-up steps and then halts.
  Repeated entries of a transition list count once on both sides. Two different moves on blank two-way tapes give
  different one-way configurations (the side bit or the absolute head position differs).
* `ntime_iff`, `parity_iff`, `utime_iff`: the classes agree for every clock that admits linear set-up.
-/

namespace StandardMTBridge

open C1Challenge Turing

attribute [local instance] blankInhabited

/-- **One-way → two-way, nondeterministic.** -/
theorem paperN_to_lean (M : Paper.NTM) :
    ∃ (V : NMachine) (a : ℕ), 0 < a ∧
      (∀ x, Nonempty (Paper.AccComp M x ≃ V.AccComp x)) ∧
      ∀ x t, Paper.AllWithin M x t → leanAllWithin V x (clock a x.length t) := by
  refine ⟨p2lPlain M, 2, by norm_num, fun x => ?_, fun x t h => ?_⟩
  · obtain ⟨d₂, hdet, hR⟩ := p2l_plain_boot M (fun i => if i = 0 then x else []) ((p2lPlain M).init x) rfl
      (p2l_init_tapes M Bool false (bootA M) x)
    obtain ⟨e₁⟩ := Paper.accEquivHist M x
    obtain ⟨e₂⟩ := (p2lBisim M Bool false (bootA M)).accEquiv
      (accA := fun c : M.Conf => M.accept c.q = true)
      (accB := fun d : Cfg (Fin (M.k + 1)) M.Γ (Bool ⊕ M.Q) => (p2lPlain M).accept d.q = true)
      (fun c d hcd => by rw [p2l_acc M Bool false (bootA M) hcd]) hR
    obtain ⟨e₃⟩ := hdet.accEquiv
      (fun d : Cfg (Fin (M.k + 1)) M.Γ (Bool ⊕ M.Q) => (p2lPlain M).accept d.q = true)
    exact ⟨e₁.trans (e₂.trans (e₃.symm.trans (accCompEquivL (p2lPlain M) x).symm))⟩
  · obtain ⟨d₂, hdet, hR⟩ := p2l_plain_boot M (fun i => if i = 0 then x else []) ((p2lPlain M).init x) rfl
      (p2l_init_tapes M Bool false (bootA M) x)
    rw [leanAllWithin_iff]
    rw [Paper.allWithin_iff] at h
    refine Sys.not_reach_mono (T := t + 2) (fun d hd => ?_) (by unfold clock; omega)
    have hd' : (lsys (p2lPlain M)).Reach ((p2lPlain M).init x) (2 + (t + 1)) d := by
      have he : t + 2 + 1 = 2 + (t + 1) := by omega
      rw [he] at hd
      exact hd
    obtain ⟨c, hc, -⟩ := (p2lBisim M Bool false (bootA M)).reach_bwd hR (hdet.reach_cancel hd')
    exact h c hc

/-- **Two-way → one-way, nondeterministic.** -/
theorem leanN_to_paper (V : NMachine) :
    ∃ (M : Paper.NTM) (a : ℕ), 0 < a ∧
      (∀ x, Nonempty (V.AccComp x ≃ Paper.AccComp M x)) ∧
      ∀ x t, leanAllWithin V x t → Paper.AllWithin M x (clock a x.length t) := by
  obtain ⟨m, e, he0⟩ := exists_tapeEquiv V.K V.inputTape
  refine ⟨l2pPlain V m e, 2, by norm_num, fun x => ?_, fun x t h => ?_⟩
  · obtain ⟨c₂, hdet, hR⟩ := l2p_plain_boot V m e e.injective he0 x
    obtain ⟨e₁⟩ := Paper.accEquivHist (l2pPlain V m e) x
    obtain ⟨e₂⟩ := (l2pBisim V m e Bool false (bootB V m) e.injective).accEquiv
      (accA := fun d : Cfg V.K V.Γ V.Q => V.accept d.q = true)
      (accB := fun c : L2PConf V m Bool => (l2pPlain V m e).accept c.q = true)
      (fun d c hdc => by rw [l2p_acc V m e Bool false (bootB V m) hdc]) hR
    obtain ⟨e₃⟩ := hdet.accEquiv (fun c : L2PConf V m Bool => (l2pPlain V m e).accept c.q = true)
    exact ⟨(accCompEquivL V x).trans (e₂.trans (e₃.symm.trans e₁.symm))⟩
  · obtain ⟨c₂, hdet, hR⟩ := l2p_plain_boot V m e e.injective he0 x
    rw [Paper.allWithin_iff]
    rw [leanAllWithin_iff] at h
    refine Sys.not_reach_mono (T := t + 2) (fun c hc => ?_) (by unfold clock; omega)
    have hc' : (Paper.psys (l2pPlain V m e)).Reach ((l2pPlain V m e).init x) (2 + (t + 1)) c := by
      have he : t + 2 + 1 = 2 + (t + 1) := by omega
      rw [he] at hc
      exact hc
    obtain ⟨d, hd, -⟩ := (l2pBisim V m e Bool false (bootB V m) e.injective).reach_bwd hR
      (hdet.reach_cancel hc')
    exact h d hd

/-! ## The classes -/

theorem nonempty_congr_equiv {α β : Type} (h : Nonempty (α ≃ β)) : Nonempty α ↔ Nonempty β := by
  obtain ⟨e⟩ := h
  exact ⟨fun ⟨a⟩ => ⟨e a⟩, fun ⟨b⟩ => ⟨e.symm b⟩⟩

theorem card_congr_equiv {α β : Type} (h : Nonempty (α ≃ β)) : Nat.card α = Nat.card β := by
  obtain ⟨e⟩ := h
  exact Nat.card_congr e

/-- `NTIME(f)` is the same class in both models. -/
theorem ntime_iff (L : List Bool → Bool) {f : ℕ → ℝ} (hf : AdmitsLinearSetup f) :
    Paper.NTIMEIn L f ↔ NTIMEIn L f := by
  obtain ⟨hf0, K, -, hKf⟩ := hf
  constructor
  · rintro ⟨M, C, hM⟩
    obtain ⟨V, a, -, hacc, hclock⟩ := paperN_to_lean M
    refine ⟨V, a * (max C 0 + K), fun x => ?_⟩
    obtain ⟨T, hT, hall, hL⟩ := hM x
    refine ⟨clock a x.length T, clock_le_lean hf0 hKf a x.length T C hT, hclock x T hall, ?_⟩
    rw [hL, accepts_iff_nonempty]
    exact nonempty_congr_equiv (hacc x)
  · rintro ⟨V, C, hV⟩
    obtain ⟨M, a, -, hacc, hclock⟩ := leanN_to_paper V
    refine ⟨M, 2 * a * (max C 0 + K), fun x => ?_⟩
    obtain ⟨T, hT, hall, hL⟩ := hV x
    refine ⟨clock a x.length T, clock_le_paper hf0 hKf a x.length T C hT, hclock x T hall, ?_⟩
    rw [hL, accepts_iff_nonempty]
    exact nonempty_congr_equiv (hacc x)

/-- `⊕TIME(f)` is the same class in both models. -/
theorem parity_iff (L : List Bool → Bool) {f : ℕ → ℝ} (hf : AdmitsLinearSetup f) :
    Paper.ParTIMEIn L f ↔ ParTIMEIn L f := by
  obtain ⟨hf0, K, -, hKf⟩ := hf
  constructor
  · rintro ⟨M, C, hM⟩
    obtain ⟨V, a, -, hacc, hclock⟩ := paperN_to_lean M
    refine ⟨V, a * (max C 0 + K), fun x => ?_⟩
    obtain ⟨T, hT, hall, hL⟩ := hM x
    refine ⟨clock a x.length T, clock_le_lean hf0 hKf a x.length T C hT, hclock x T hall, ?_⟩
    have hc : V.acc x = Paper.acc M x := (card_congr_equiv (hacc x)).symm
    rw [hL, hc]
  · rintro ⟨V, C, hV⟩
    obtain ⟨M, a, -, hacc, hclock⟩ := leanN_to_paper V
    refine ⟨M, 2 * a * (max C 0 + K), fun x => ?_⟩
    obtain ⟨T, hT, hall, hL⟩ := hV x
    refine ⟨clock a x.length T, clock_le_paper hf0 hKf a x.length T C hT, hclock x T hall, ?_⟩
    have hc : Paper.acc M x = V.acc x := (card_congr_equiv (hacc x)).symm
    rw [hL, hc]

/-- `UTIME(f)` is the same class in both models. -/
theorem utime_iff (L : List Bool → Bool) {f : ℕ → ℝ} (hf : AdmitsLinearSetup f) :
    Paper.UTIMEIn L f ↔ UTIMEIn L f := by
  obtain ⟨hf0, K, -, hKf⟩ := hf
  constructor
  · rintro ⟨M, C, hM⟩
    obtain ⟨V, a, -, hacc, hclock⟩ := paperN_to_lean M
    refine ⟨V, a * (max C 0 + K), fun x => ?_⟩
    obtain ⟨T, hT, hall, hle, hL⟩ := hM x
    have hc : V.acc x = Paper.acc M x := (card_congr_equiv (hacc x)).symm
    refine ⟨clock a x.length T, clock_le_lean hf0 hKf a x.length T C hT, hclock x T hall, ?_, ?_⟩
    · rw [hc]; exact hle
    · rw [hL, hc]
  · rintro ⟨V, C, hV⟩
    obtain ⟨M, a, -, hacc, hclock⟩ := leanN_to_paper V
    refine ⟨M, 2 * a * (max C 0 + K), fun x => ?_⟩
    obtain ⟨T, hT, hall, hle, hL⟩ := hV x
    have hc : Paper.acc M x = V.acc x := (card_congr_equiv (hacc x)).symm
    refine ⟨clock a x.length T, clock_le_paper hf0 hKf a x.length T C hT, hclock x T hall, ?_, ?_⟩
    · rw [hc]; exact hle
    · rw [hL, hc]

end StandardMTBridge
