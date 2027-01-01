module
public import Corner.PhysicalForms
public import Resonant.Profiles

/-! Identification of the two-component weak jets with the closed graph of
the weighted energy space on the line. The test space in LineDomain is used
only to recover weak derivatives. The eigen-equation is tested on all jets. -/
@[expose] public noncomputable section
namespace Corner.Energy
open Set MeasureTheory Filter Topology Tangential.LineForm
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false

variable {W : Weight} {V : Line} {d : ℝ}

/-- A positive shift in the form norm, comparable with the confinement weight. -/
structure Shift (V : Line) (W : Weight) (d : ℝ) : Prop where
  lower : ∀ t, |t| ≤ W t ^ 2
  equation : ∀ t, 1 + W t ^ 2 = 2*V t + d
  upper : ∃ B : ℝ, 0 < B ∧ ∀ t, W t ^ 2 ≤ B * (1 + |t|)

lemma shift (hV : Matched V) : ∃ W d, Shift V W d := by
  obtain ⟨W,d,h₁,h₂⟩ := weight_exists hV.confines
  obtain ⟨C,hC,hc⟩ := hV.2.2
  refine ⟨W,d,h₁,h₂,2*C+|d|+2,by positivity,fun t => ?_⟩
  nlinarith [h₂ t,(abs_le.mp (hc t)).2, le_abs_self d,abs_nonneg t,abs_nonneg d,
    mul_nonneg hC.le (abs_nonneg t),mul_nonneg (abs_nonneg d) (abs_nonneg t)]

def Represents (u : graph W) (f : LineJet) : Prop :=
  ⇑(J W u) =ᵐ[volume] f.val ∧ ⇑(D W u) =ᵐ[volume] f.slope

variable {u v : graph W} {f g : LineJet}

lemma Represents.value (h : Represents u f) : MemLp f.val 2 volume :=
  (Lp.memLp _).ae_eq h.1

lemma Represents.slope (h : Represents u f) : MemLp f.slope 2 volume :=
  (Lp.memLp _).ae_eq h.2

lemma Represents.weighted (h : Represents u f) :
    ⇑(M W u) =ᵐ[volume] fun t => W t * f.val t :=
  (weight_ae u).trans (EventuallyEq.rfl.mul h.1)

lemma Represents.weightMem (h : Represents u f) :
    MemLp (fun t => W t * f.val t) 2 volume := (Lp.memLp _).ae_eq h.weighted

lemma Represents.norm_sq (h : Represents u f) :
    ‖J W u‖^2 = ∫ t, f.val t ^ 2 :=
  (Tangential.LineForm.norm_sq _).trans (integral_congr_ae (h.1.mono fun _ e => congrArg (fun x => x^2) e))

lemma integral_test (hv : MemLp f.val 2 volume) (hd : MemLp f.slope 2 volume) (φ : Test) :
    (∫ s, f.val s * deriv φ.1 s + f.slope s * φ.1 s) =
      (∫ s, deriv φ.1 s * f.val s) + (∫ s, φ.1 s * f.slope s) := by
  have hi : Integrable (fun t => deriv φ.1 t * f.val t) :=
    ((Lp.memLp _).ae_eq (testD_ae φ)).integrable_mul hv
  have hj : Integrable (fun t => φ.1 t * f.slope t) :=
    ((Lp.memLp _).ae_eq (test_ae φ)).integrable_mul hd
  rw [← integral_add hi hj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => by change _ + _ = _ * _ + _ * _; ring)

lemma Represents.domain (h : Represents u f) (hs : Shift V W d) : LineDomain f := by
  refine ⟨h.value,h.slope,?_,fun w hw hc => ?_⟩
  · have hm := (continuous_id.abs.aestronglyMeasurable (μ := (volume : Measure ℝ))).mul
      (h.value.integrable_sq.aestronglyMeasurable)
    refine h.weightMem.integrable_sq.mono' hm ?_
    filter_upwards with t
    change ‖|t| * f.val t ^ 2‖ ≤ (W t * f.val t)^2
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow]
    exact mul_le_mul_of_nonneg_right (hs.lower _) (sq_nonneg _)
  · let φ : Test := ⟨w,hw,hc⟩
    have he : ⟪testD φ,J W u⟫ = -⟪test φ,D W u⟫ := ((mem_graph W _).mp u.property φ).1
    rw [inner_ae (testD_ae _) h.1,inner_ae (test_ae _) h.2] at he
    exact (integral_test h.value h.slope φ).trans (add_eq_zero_iff_eq_neg.mpr he)

lemma weight_mem (hs : Shift V W d) (hf : LineDomain f) :
    MemLp (fun t => W t * f.val t) 2 volume := by
  have hm : AEStronglyMeasurable (fun t => W t * f.val t) volume :=
    W.continuous.aestronglyMeasurable.mul hf.1.aestronglyMeasurable
  obtain ⟨B,hB,hb⟩ := hs.upper
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  refine ((hf.1.integrable_sq.add hf.2.2.1).const_mul B).mono' (by simp only [sq]; exact hm.mul hm) ?_
  filter_upwards with t
  change ‖(W t * f.val t)^2‖ ≤ B * (f.val t^2 + |t| * f.val t^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
  exact (mul_le_mul_of_nonneg_right (hb t) (sq_nonneg _)).trans_eq (by ring)

lemma represent (hs : Shift V W d) (hf : LineDomain f) : ∃ u : graph W, Represents u f := by
  let F := hf.1.toLp f.val
  let G := hf.2.1.toLp f.slope
  let T := (weight_mem hs hf).toLp _
  have hF : ⇑F =ᵐ[volume] f.val := MemLp.coeFn_toLp _
  have hG : ⇑G =ᵐ[volume] f.slope := MemLp.coeFn_toLp _
  have hT : ⇑T =ᵐ[volume] fun t => W t * f.val t := MemLp.coeFn_toLp _
  let x : Triple := WithLp.toLp 2 (F,WithLp.toLp 2 (G,T))
  suffices hx : x ∈ graph W from ⟨⟨x,hx⟩,hF,hG⟩
  apply (mem_graph W x).mpr
  intro φ
  change ⟪testD φ,F⟫ = -⟪test φ,G⟫ ∧ ⟪testW W φ,F⟫ = ⟪test φ,T⟫
  rw [inner_ae (testD_ae _) hF,inner_ae (test_ae _) hG,
      inner_ae (testW_ae _ _) hF,inner_ae (test_ae _) hT]
  refine ⟨add_eq_zero_iff_eq_neg.mp ?_, integral_congr_ae (Eventually.of_forall fun t => by ring)⟩
  rw [← integral_test hf.1 hf.2.1 φ]
  exact hf.2.2.2 _ φ.2.1 φ.2.2

lemma pairing (h : Represents u f) (k : Represents v g) (hs : Shift V W d) :
    lineForm V f g = ⟪u,v⟫ - d * ⟪J W u,J W v⟫ := by
  rw [graph_inner,inner_ae h.1 k.1,inner_ae h.2 k.2,inner_ae h.weighted k.weighted]
  have h₁ : Integrable (fun t => f.val t * g.val t) := h.value.integrable_mul k.value
  have h₂ : Integrable (fun t => f.slope t * g.slope t) := h.slope.integrable_mul k.slope
  have h₃ : Integrable (fun t => (W t * f.val t) * (W t * g.val t)) :=
    h.weightMem.integrable_mul k.weightMem
  have h₂₃ : Integrable (fun t => f.slope t * g.slope t + (W t * f.val t) * (W t * g.val t)) :=
    h₂.add h₃
  have h₁₂₃ : Integrable (fun t => f.val t * g.val t +
      (f.slope t * g.slope t + (W t * f.val t) * (W t * g.val t))) := h₁.add h₂₃
  rw [← integral_add h₂ h₃,← integral_add h₁ h₂₃,← integral_const_mul,
      ← integral_sub h₁₂₃ (h₁.const_mul d)]
  apply integral_congr_ae
  filter_upwards with t
  linear_combination -(f.val t * g.val t) * hs.equation t

lemma weak_iff (h : Represents u f) (hs : Shift V W d) (l : ℝ) :
    WeakLineMode V l f ↔ ‖J W u‖ = 1 ∧ Eigen u (l+d) := by
  constructor
  · rintro ⟨_,hn,he⟩
    refine ⟨?_,fun v => ?_⟩
    · nlinarith [h.norm_sq,norm_nonneg (J W u)]
    · let g : LineJet := ⟨J W v,D W v⟩
      have k : Represents v g := ⟨EventuallyEq.rfl,EventuallyEq.rfl⟩
      have he' := he g (k.domain hs)
      rw [pairing k h hs,← inner_ae k.1 h.1,real_inner_comm u,real_inner_comm (J W u)] at he'
      linarith
  · rintro ⟨hn,he⟩
    refine ⟨h.domain hs,by rw [← h.norm_sq,hn]; norm_num,fun g hg => ?_⟩
    obtain ⟨v,k⟩ := represent hs hg
    rw [pairing k h hs,← inner_ae k.1 h.1,real_inner_comm u,real_inner_comm (J W u),he]
    ring

lemma weak_classical (hs : Shift V W d) {l : ℝ} (hf : WeakLineMode V l f) :
    ∃ w, LineMode V l w ∧ f.same (lineJet w) := by
  obtain ⟨u,h⟩ := represent hs hf.1
  obtain ⟨hn,he⟩ := (weak_iff h hs l).mp hf
  have hh := he.mode hn hs.equation
  rw [add_sub_cancel_right] at hh
  exact ⟨rep u,mode_of_transfer hh.1 hh.2,h.1.symm.trans (rep_ae u),
    h.2.symm.trans he.classical.2.2⟩

lemma of_eigen (hs : Shift V W d) {k : ℝ} (hn : ‖J W u‖ = 1) (he : Eigen u k) :
    WeakLineMode V (k-d) (lineJet (rep u)) := by
  have h : Represents u (lineJet (rep u)) := ⟨rep_ae u,he.classical.2.2⟩
  exact (weak_iff h hs _).mpr ⟨hn,by rwa [sub_add_cancel]⟩

end Corner.Energy
