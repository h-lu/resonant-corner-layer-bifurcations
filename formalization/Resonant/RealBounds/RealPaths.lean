module
public import Resonant.RealBounds.Small

@[expose] public noncomputable section
namespace Corner.RealBounds
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed Turning
variable {ι : Type} {R : Regime ι} {σ x : ι → ℝ} {I : ι → ℕ} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
  {H : ℕ → ℝ} {J : ℕ → ℕ} {p c K T L A₀ β q : ℝ} {F : ι → Family N} {W : ι → FieldsW N}
  {Φ : ℕ → Family N} {Ψ : ℕ → FieldsW N} {ξ : ι → E N}


variable {hh : Down H}

lemma DataOn.zero (s : DataOn B U hh J L A₀ K T p Φ Ψ) :
    Sample B U (window hh p) Prod.snd 0 (label J) L A₀ K T p := by
  refine ⟨s.frame,s.small,s.power,?_⟩
  apply boxes_iff.mpr
  exact Eventually.of_forall fun i _ ht => ⟨abs_le.mp ht,abs_le.mp
    (abs_zero.le.trans (Real.rpow_nonneg (hh.1 i).le _))⟩

lemma DataOn.tiny (s : DataOn B U hh J L A₀ K T p Φ Ψ)
    (hb : SeqFlat H (fun j => value B U (H j) (J j) 0)) (a : ℝ) :
    ∀ᶠ i in atTop, RealSmall B.d.Ω (H i) p
      (basePath B.d U (charts B U H J K Φ Ψ i)) (H i^a) := by
  let R := window hh p
  have hp : RealBounds.panels B U R (label J) K T p (Φ ∘ Prod.fst) (Ψ ∘ Prod.fst) :=
    (boxes_fst (centers hh) p).eventually s.panels
  obtain ⟨hw,hd⟩ := s.zero.tiny hp
  have he := (flat_error s.frame.reg s.frame.flat s.frame.time 0 0).base.val
  have hb' := at_center hh hb a
  obtain ⟨q,hq⟩ := (short_iff.mp hb').exists
  filter_upwards [s.panels,hq,boxes_iff.mp (hw a),boxes_iff.mp (hd a),boxes_iff.mp (he a)]
    with i hi h₁ h₂ h₃ h₄
  refine ⟨h₁ 0 (abs_zero.le.trans (Real.rpow_nonneg (hh.1 i).le q)),?_⟩
  intro t ht y hy
  have hti := abs_le.mpr ht
  have hg : ∀ᶠ x in 𝓝 (0:ℝ), GraphPoint B U (J i) (H i) ((H i^K)^4) (Φ i) (Ψ i) t x :=
    (abs_near (by rw [abs_zero]; exact Real.rpow_pos_of_pos (hh.1 i) T)).mono
      fun x hx => hi.graph (t,x) ⟨ht,abs_le.mp hx⟩
  let z : B.d.closed := ⟨y,hy⟩
  refine ⟨?_,?_,?_⟩
  · change |residual B.d U (timeH (H i) t) y| ≤ _
    rw [hg.self_of_nhds.sec.res z,← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (h₄ t hti)
  · change |(field (Ψ i) (H i) t 0 - (0:ℝ) • Φ i t) y| ≤ _
    rw [zero_smul,sub_zero,hg.self_of_nhds.rep z,← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (h₂ t hti)
  · change |deriv (fun x => (field (Ψ i) (H i) t x - x • Φ i t) y) 0| ≤ _
    rw [correction_deriv hg hy,← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (h₃ t hti)

def fixedPaths (d : Data N) (U : Family N) (χ : ℕ → ScalarChart N) :=
  fun i (_ : Unit) => basePath d U (χ i)

theorem real_paths (s : FamilyBounds B U H J L A₀ c K T q β p Φ Ψ)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (hf : FrameBounds B U (window hh p) Prod.snd (label J) L A₀)
    (ht : Tendsto (curve B U H J K) (window hh p).l (𝓝 0)) (hT : 5*K < T) :
    RealPaths B.d.Ω H L A₀ T p (fixedPaths B.d U (charts B U H J K Φ Ψ)) := by
  have h := data_on s hf ht hT
  refine ⟨s.strips.mono fun _ hi _ => Eventually.of_forall hi.real,fun n => ?_,fun a _ => ?_⟩
  · obtain ⟨C,hc,hj⟩ := h.jets hv hl hu n
    exact ⟨C,hc,hj.mono fun _ hi _ => hi⟩
  exact ⟨1,one_pos,(h.tiny s.prepared.start a).mono fun _ hi _ => by rw [one_mul]; exact hi⟩

end Corner.RealBounds
