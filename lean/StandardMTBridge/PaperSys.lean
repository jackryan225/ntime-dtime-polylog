import StandardMTBridge.Sys
import StandardMTBridge.PaperModel

/-!
# The textbook model as a labelled transition system

* `psys M`: configurations of `M`, labelled by transition values. `hsys M`: configurations labelled by the successor
  configuration, so that its runs are the computation histories of `PaperModel`.
* `histBisim`: because of the syntactic convention on the endmarker, different transition values lead to different
  configurations (absolute head positions distinguish the moves); so histories and sequences of transition values are
  the same thing (`accEquivHist`).
* `NTM.detOf`: a machine with at most one transition everywhere as a `DTM`.
-/

namespace StandardMTBridge
namespace Paper

open Sys

/-- `M` labelled by its transition values. -/
abbrev psys (M : NTM) : Sys where
  S := M.Conf
  Λ := M.Q × (Fin (M.k + 1) → M.Γ) × (Fin (M.k + 1) → Move)
  en := fun c o => o ∈ M.δ c.q c.scan
  ap := fun c o => c.apply o

/-- `M` labelled by the successor configuration. -/
abbrev hsys (M : NTM) : Sys where
  S := M.Conf
  Λ := M.Conf
  en := fun c c' => M.Step c c'
  ap := fun _ c' => c'

variable (M : NTM)

theorem psys_halted (c : M.Conf) : (psys M).Halted c ↔ M.Halted c :=
  (List.eq_nil_iff_forall_not_mem (l := M.δ c.q c.scan)).symm

theorem psys_reach : ∀ (t : ℕ) (c c' : M.Conf), (psys M).Reach c t c' ↔ M.Reach c t c'
  | 0, c, c' => reach_zero
  | t + 1, c, c' => by
    refine reach_succ.trans ?_
    constructor
    · rintro ⟨o, ho, hr⟩
      exact ⟨c.apply o, ⟨o, ho, rfl⟩, (psys_reach t _ c').1 hr⟩
    · rintro ⟨c₁, ⟨o, ho, rfl⟩, hr⟩
      exact ⟨o, ho, (psys_reach t _ c').2 hr⟩

theorem hsys_run : ∀ (cs : List M.Conf) (c : M.Conf), (hsys M).Run c cs ↔ M.Chain c cs
  | [], _ => Iff.rfl
  | c' :: cs, _ => and_congr Iff.rfl (hsys_run cs c')

theorem hsys_after : ∀ (cs : List M.Conf) (c : M.Conf), (hsys M).after c cs = M.last c cs
  | [], _ => rfl
  | c' :: cs, _ => hsys_after cs c'

theorem hsys_halted (c : M.Conf) : (hsys M).Halted c ↔ M.Halted c := by
  constructor
  · intro h
    refine List.eq_nil_iff_forall_not_mem.2 fun o ho => h (c.apply o) ⟨o, ho, rfl⟩
  · rintro h c' ⟨o, ho, -⟩
    have h' : M.δ c.q c.scan = [] := h
    rw [h'] at ho
    cases ho

/-- The accepting computations of `PaperModel` are the halted accepting runs of `hsys`. -/
def accCompEquiv (x : List Bool) :
    AccComp M x ≃ (hsys M).AccRun (fun c => M.accept c.q = true) (M.init x) :=
  Equiv.subtypeEquivRight fun cs => by
    rw [hsys_run, hsys_after, hsys_halted]

/-! ## Histories and sequences of transition values -/

theorem Move.apply_inj {m₁ m₂ : Move} {h : ℕ} (h₁ : h = 0 → m₁ ≠ Move.left) (h₂ : h = 0 → m₂ ≠ Move.left)
    (he : m₁.apply h = m₂.apply h) : m₁ = m₂ := by
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0
    have h₁' := h₁ rfl
    have h₂' := h₂ rfl
    cases m₁ <;> cases m₂ <;> simp_all [Move.apply]
  · cases m₁ <;> cases m₂ <;> simp [Move.apply] at he ⊢ <;> omega

/-- Legal transition values with the same effect on a configuration are equal. -/
theorem apply_inj {c : M.Conf} (hc : ∀ i, c.tape i 0 = M.marker)
    {o₁ o₂ : M.Q × (Fin (M.k + 1) → M.Γ) × (Fin (M.k + 1) → Move)}
    (h₁ : o₁ ∈ M.δ c.q c.scan) (h₂ : o₂ ∈ M.δ c.q c.scan) (he : c.apply o₁ = c.apply o₂) : o₁ = o₂ := by
  have hq : o₁.1 = o₂.1 := congrArg Cfg.q he
  have hw : o₁.2.1 = o₂.2.1 := by
    funext i
    have h := congrFun (congrFun (congrArg Cfg.tape he) i) (c.head i)
    have h' : Function.update (c.tape i) (c.head i) (o₁.2.1 i) (c.head i) =
        Function.update (c.tape i) (c.head i) (o₂.2.1 i) (c.head i) := h
    rwa [Function.update_self, Function.update_self] at h'
  have hm : o₁.2.2 = o₂.2.2 := by
    funext i
    have h : (o₁.2.2 i).apply (c.head i) = (o₂.2.2 i).apply (c.head i) :=
      congrFun (congrArg Cfg.head he) i
    have hs : c.head i = 0 → c.scan i = M.marker := by
      intro h0
      show c.tape i (c.head i) = M.marker
      rw [h0]
      exact hc i
    exact Move.apply_inj (fun h0 => (M.legal _ _ o₁ h₁ i).2 (hs h0))
      (fun h0 => (M.legal _ _ o₂ h₂ i).2 (hs h0)) h
  exact Prod.ext hq (Prod.ext hw hm)

/-- Transition values and successor configurations correspond, as long as cell `0` holds the endmarker. -/
def histBisim : Bisim (psys M) (hsys M) where
  R := fun a b => a = b ∧ ∀ i, a.tape i 0 = M.marker
  φ := fun a _ o => a.apply o
  fwd_en := by
    rintro a b l ⟨rfl, -⟩ hl
    exact ⟨l, hl, rfl⟩
  fwd_R := by
    rintro a b l ⟨rfl, hm⟩ hl
    exact ⟨rfl, M.step_marker hm ⟨l, hl, rfl⟩⟩
  bwd := by
    rintro a b c' ⟨rfl, -⟩ ⟨o, ho, rfl⟩
    exact ⟨o, ho, rfl⟩
  inj := by
    rintro a b l₁ l₂ ⟨rfl, hm⟩ h₁ h₂ he
    exact apply_inj M hm h₁ h₂ he

/-- The accepting computations (histories) from an initial configuration are the halted accepting sequences of
transition values. -/
theorem accEquivHist (x : List Bool) :
    Nonempty (AccComp M x ≃ (psys M).AccRun (fun c => M.accept c.q = true) (M.init x)) := by
  obtain ⟨e⟩ := (histBisim M).accEquiv (accA := fun c => M.accept c.q = true)
    (accB := fun c => M.accept c.q = true)
    (by rintro a b ⟨rfl, -⟩; exact Iff.rfl)
    (a := M.init x) (b := M.init x) ⟨rfl, M.initWith_marker _⟩
  exact ⟨(accCompEquiv M x).trans e.symm⟩

theorem allWithin_iff (x : List Bool) (T : ℕ) :
    AllWithin M x T ↔ ∀ c, ¬ (psys M).Reach (M.init x) (T + 1) c :=
  forall_congr' fun c => not_congr (psys_reach M (T + 1) (M.init x) c).symm

/-! ## Deterministic machines -/

theorem psys_det (D : DTM) : (psys D.toNTM).Det := by
  intro c o₁ o₂ h₁ h₂
  have h₁' : o₁ ∈ (D.δ c.q c.scan).toList := h₁
  have h₂' : o₂ ∈ (D.δ c.q c.scan).toList := h₂
  cases hδ : D.δ c.q c.scan with
  | none => rw [hδ] at h₁'; cases h₁'
  | some o =>
    rw [hδ] at h₁' h₂'
    rw [List.mem_singleton.1 h₁', List.mem_singleton.1 h₂']

theorem haltsWithin_iff (D : DTM) (x : List Bool) (b : Bool) (T : ℕ) :
    HaltsWithin D x b T ↔ ∃ t ≤ T, ∃ c : D.toNTM.Conf,
      (psys D.toNTM).Reach (D.toNTM.init x) t c ∧ (psys D.toNTM).Halted c ∧ D.accept c.q = b := by
  unfold HaltsWithin
  simp only [psys_reach, psys_halted]

theorem pairHaltsWithin_iff (P : Verifier) (x w : List Bool) (b : Bool) (T : ℕ) :
    PairHaltsWithin P x w b T ↔ ∃ t ≤ T, ∃ c : P.toNTM.Conf,
      (psys P.toNTM).Reach (P.toNTM.initPair x w) t c ∧ (psys P.toNTM).Halted c ∧ P.accept c.q = b := by
  unfold PairHaltsWithin
  simp only [psys_reach, psys_halted]

theorem pairHaltsWithin_mono {P : Verifier} {x w : List Bool} {b : Bool} {T T' : ℕ}
    (h : PairHaltsWithin P x w b T) (hle : T ≤ T') : PairHaltsWithin P x w b T' := by
  obtain ⟨t, ht, r⟩ := h
  exact ⟨t, le_trans ht hle, r⟩

theorem haltsWithin_mono {D : DTM} {x : List Bool} {b : Bool} {T T' : ℕ}
    (h : HaltsWithin D x b T) (hle : T ≤ T') : HaltsWithin D x b T' := by
  obtain ⟨t, ht, r⟩ := h
  exact ⟨t, le_trans ht hle, r⟩

/-- A verifier has one answer. -/
theorem pairHalts_unique {P : Verifier} {x w : List Bool} {b b' : Bool} {T T' : ℕ}
    (h : PairHaltsWithin P x w b T) (h' : PairHaltsWithin P x w b' T') : b = b' := by
  obtain ⟨t, -, c, hr, hh, rfl⟩ := (pairHaltsWithin_iff P x w b T).1 h
  obtain ⟨t', -, c', hr', hh', rfl⟩ := (pairHaltsWithin_iff P x w b' T').1 h'
  rw [(psys_det P.toDTM).halt_unique hr hh hr' hh']

/-- A machine with at most one transition for each state and scanned tuple, as a deterministic machine. -/
def NTM.detOf (N : NTM) : DTM where
  k := N.k
  Γ := N.Γ
  blank := N.blank
  marker := N.marker
  bit := N.bit
  bit_injective := N.bit_injective
  bit_ne_blank := N.bit_ne_blank
  bit_ne_marker := N.bit_ne_marker
  marker_ne_blank := N.marker_ne_blank
  Q := N.Q
  start := N.start
  δ := fun q s => (N.δ q s).head?
  accept := N.accept
  legal := fun q s o ho => N.legal q s o (List.mem_of_mem_head? ho)

theorem mem_head?_toList {α : Type} {l : List α} (h : l.length ≤ 1) (a : α) :
    a ∈ l.head?.toList ↔ a ∈ l := by
  match l, h with
  | [], _ => simp
  | [b], _ => simp
  | _ :: _ :: _, h => simp at h

theorem reach_detOf {N : NTM} (h : ∀ q s, (N.δ q s).length ≤ 1) {c c' : N.Conf} {t : ℕ} :
    (psys N.detOf.toNTM).Reach c t c' ↔ (psys N).Reach c t c' :=
  reach_congr (S := N.Conf) (Λ := N.Q × (Fin (N.k + 1) → N.Γ) × (Fin (N.k + 1) → Move))
    (en₁ := fun c o => o ∈ ((N.δ c.q c.scan).head?).toList) (en₂ := fun c o => o ∈ N.δ c.q c.scan)
    (ap := fun c o => c.apply o) (fun _ o => mem_head?_toList (h _ _) o)

theorem halted_detOf {N : NTM} (h : ∀ q s, (N.δ q s).length ≤ 1) {c : N.Conf} :
    (psys N.detOf.toNTM).Halted c ↔ (psys N).Halted c :=
  halted_congr (S := N.Conf) (Λ := N.Q × (Fin (N.k + 1) → N.Γ) × (Fin (N.k + 1) → Move))
    (en₁ := fun c o => o ∈ ((N.δ c.q c.scan).head?).toList) (en₂ := fun c o => o ∈ N.δ c.q c.scan)
    (ap := fun c o => c.apply o) (fun _ o => mem_head?_toList (h _ _) o)

end Paper
end StandardMTBridge
