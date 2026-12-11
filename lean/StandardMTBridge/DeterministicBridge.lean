import StandardMTBridge.Boot

/-!
# Deterministic simulations in both directions

* `paperD_to_lean`: one-way endmarked `Paper.DTM` → two-way `C1Challenge.Machine`, within `clock a |x| t`.
* `leanD_to_paper`: two-way `C1Challenge.Machine` → one-way endmarked `Paper.DTM` (two-track folding `i` / `-1 - i`
  with one side bit per tape in the finite control), within `clock a |x| t`.
* `dtime_iff`: `DTIME(f)` is the same class in both models, for every clock that admits linear set-up.

The compiled machines are the ones of the nondeterministic bridge; a source with at most one transition everywhere
gives a target with at most one transition everywhere.
-/

namespace StandardMTBridge

open C1Challenge Turing

attribute [local instance] blankInhabited

theorem toNTM_length (D : Paper.DTM) (q : D.Q) (s : Fin (D.k + 1) → D.Γ) : (D.toNTM.δ q s).length ≤ 1 := by
  show (D.δ q s).toList.length ≤ 1
  cases D.δ q s <;> simp

theorem toN_length (D : Machine) (q : D.Q) (s : D.K → D.Γ) : ((NTimeGuards.toN D).code q s).length ≤ 1 := by
  show (D.code q s).toList.length ≤ 1
  cases D.code q s <;> simp

/-- **One-way → two-way, deterministic.** -/
theorem paperD_to_lean (M : Paper.DTM) :
    ∃ (V : Machine) (a : ℕ), 0 < a ∧
      ∀ x b t, Paper.HaltsWithin M x b t → HaltsWithin V x b (clock a x.length t) := by
  have hlen := p2l_code_length M.toNTM Bool false (bootA M.toNTM) (toNTM_length M)
  refine ⟨detOf (p2lPlain M.toNTM), 2, by norm_num, fun x b t h => ?_⟩
  obtain ⟨t', ht', c, hc, hh, hb⟩ := (Paper.haltsWithin_iff M x b t).1 h
  obtain ⟨d₂, hdet, hR⟩ := p2l_plain_boot M.toNTM (fun i => if i = 0 then x else [])
    ((p2lPlain M.toNTM).init x) rfl (p2l_init_tapes M.toNTM Bool false (bootA M.toNTM) x)
  obtain ⟨d, hd, hRd⟩ := (p2lBisim M.toNTM Bool false (bootA M.toNTM)).reach_fwd hR hc
  have hhalt := ((p2lBisim M.toNTM Bool false (bootA M.toNTM)).halted_iff hRd).1 hh
  have hacc : (p2lPlain M.toNTM).accept d.q = b := by
    rw [p2l_acc M.toNTM Bool false (bootA M.toNTM) hRd]
    exact hb
  exact haltsWithin_mono (haltsWithin_detOf hlen (hdet.reach.trans hd) hhalt hacc)
    (by unfold clock; omega)

/-- **Two-way → one-way, deterministic** (two-track folding). -/
theorem leanD_to_paper (V : Machine) :
    ∃ (M : Paper.DTM) (a : ℕ), 0 < a ∧
      ∀ x b t, HaltsWithin V x b t → Paper.HaltsWithin M x b (clock a x.length t) := by
  obtain ⟨m, e, he0⟩ := exists_tapeEquiv V.K V.inputTape
  let W := NTimeGuards.toN V
  have hlen := l2p_code_length W m e Bool false (bootB W m) (toN_length V)
  refine ⟨(l2pPlain W m e).detOf, 2, by norm_num, fun x b t h => ?_⟩
  obtain ⟨t', ht', d, hd, hh, hb⟩ := (haltsWithin_iff V x b t).1 h
  obtain ⟨c₂, hdet, hR⟩ := l2p_plain_boot W m e e.injective he0 x
  obtain ⟨c, hc, hRc⟩ := (l2pBisim W m e Bool false (bootB W m) e.injective).reach_fwd hR hd
  have hhalt := ((l2pBisim W m e Bool false (bootB W m) e.injective).halted_iff hRc).1 hh
  have hacc : (l2pPlain W m e).accept c.q = b := by
    rw [l2p_acc W m e Bool false (bootB W m) hRc]
    exact hb
  refine (Paper.haltsWithin_iff _ x b _).2 ⟨2 + t', by unfold clock; omega, c, ?_, ?_, hacc⟩
  · exact (Paper.reach_detOf hlen).2 (hdet.reach.trans hc)
  · exact (Paper.halted_detOf hlen).2 hhalt

/-- `DTIME(f)` is the same class in both models. -/
theorem dtime_iff (L : List Bool → Bool) {f : ℕ → ℝ} (hf : AdmitsLinearSetup f) :
    Paper.DTIMEIn L f ↔ DTIMEIn L f := by
  obtain ⟨hf0, K, -, hKf⟩ := hf
  constructor
  · rintro ⟨M, C, hM⟩
    obtain ⟨V, a, -, hV⟩ := paperD_to_lean M
    refine ⟨V, a * (max C 0 + K), fun x => ?_⟩
    obtain ⟨T, hT, hH⟩ := hM x
    exact ⟨clock a x.length T, clock_le_lean hf0 hKf a x.length T C hT, hV x _ T hH⟩
  · rintro ⟨V, C, hV⟩
    obtain ⟨M, a, -, hM⟩ := leanD_to_paper V
    refine ⟨M, 2 * a * (max C 0 + K), fun x => ?_⟩
    obtain ⟨T, hT, hH⟩ := hV x
    exact ⟨clock a x.length T, clock_le_paper hf0 hKf a x.length T C hT, hM x _ T hH⟩

end StandardMTBridge
