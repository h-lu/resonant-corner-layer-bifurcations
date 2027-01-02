module
public import Proofs.Spectrum.Rayleigh
public import Proofs.Spectrum.Simple

/-! Restrict an eigenfunction to a half-line. At a zero there is no singular
term in its first distributional derivative. -/
@[expose] public noncomputable section
namespace Tangential.LineForm
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace

def cut (a : ℝ) (f : H) : H := ((Lp.memLp f).indicator
    (measurableSet_Ioi (a := a)).nullMeasurableSet).toLp _

lemma cut_ae {f : H} {g : Line} (he : ⇑f =ᵐ[volume] g) (a : ℝ) :
    ⇑(cut a f) =ᵐ[volume] (Ioi a).indicator g := by
  have h : ⇑(cut a f) =ᵐ[volume] (Ioi a).indicator (⇑f) := MemLp.coeFn_toLp _
  filter_upwards [h,he] with t ht hg
  rw [ht]; by_cases h' : t ∈ Ioi a <;> simp [h',hg]

lemma cut_inner (f : H) (a : ℝ) : ⟪f,cut a f⟫ = ⟪cut a f,cut a f⟫ := by
  rw [integral_inner,integral_inner]
  apply integral_congr_ae
  filter_upwards [cut_ae (f := f) EventuallyEq.rfl a] with x hx
  rw [hx]; by_cases h : x ∈ Ioi a <;> simp [h]

lemma inner_cut {g f : H} {v w : Line} (hg : ⇑g =ᵐ[volume] v) (hf : ⇑f =ᵐ[volume] w)
    (a : ℝ) : ⟪g,cut a f⟫ = ∫ t in Ioi a, v t * w t := by
  rw [inner_ae hg (cut_ae hf a),← integral_indicator (f := fun t => v t * w t) measurableSet_Ioi]
  exact integral_congr_ae (Eventually.of_forall fun t => (indicator_mul_right _ _ _).symm)

lemma test_limit (φ : Test) (f : Line) : Tendsto (fun t => φ.1 t*f t) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := φ.2.2.isCompact.bddAbove
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop B] with t ht
  have he : φ.1 t = 0 := by
    by_contra! hn
    exact ht.not_ge (hB (subset_tsupport _ hn))
  simp [he]

lemma test_ibp {f : Line} (hc : ContDiff ℝ 2 f) {a : ℝ} (ha : f a = 0) (φ : Test) :
    (∫ t in Ioi a, deriv φ.1 t * f t) = -(∫ t in Ioi a, φ.1 t * deriv f t) := by
  have h1 : Integrable (fun t => deriv φ.1 t * f t) :=
    ((φ.2.1.continuous_deriv (by simp)).mul hc.continuous).integrable_of_hasCompactSupport
      φ.2.2.deriv.mul_right
  have h2 : Integrable (fun t => φ.1 t * deriv f t) :=
    (φ.2.1.continuous.mul (hc.continuous_deriv (by decide))).integrable_of_hasCompactSupport
      φ.2.2.mul_right
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (f := fun t => φ.1 t * f t)
    (f' := fun t => deriv φ.1 t * f t + φ.1 t * deriv f t)
    (fun t _ => (φ.2.1.differentiable (by simp) t).hasDerivAt.mul
      (hc.differentiable (by decide) t).hasDerivAt) (h1.add h2).integrableOn (test_limit φ f)
  rw [integral_add h1.integrableOn h2.integrableOn,ha,mul_zero,sub_zero] at hh
  exact add_eq_zero_iff_eq_neg.mp hh

variable {A : Weight} {u : graph A} {κ : ℝ}

lemma Eigen.cut_mem (h : Eigen u κ) {a : ℝ} (ha : rep u a = 0) :
    ∃ v : graph A, J A v = cut a (J A u) ∧ D A v = cut a (D A u) ∧ M A v = cut a (M A u) := by
  let x : Triple := WithLp.toLp 2 (cut a (J A u),WithLp.toLp 2 (cut a (D A u),cut a (M A u)))
  suffices hx : x ∈ graph A from ⟨⟨x,hx⟩,rfl,rfl,rfl⟩
  apply (mem_graph A x).mpr
  intro φ
  change ⟪testD φ,cut a (J A u)⟫ = -⟪test φ,cut a (D A u)⟫ ∧
    ⟪testW A φ,cut a (J A u)⟫ = ⟪test φ,cut a (M A u)⟫
  have hh := h.classical
  rw [inner_cut (testD_ae _) (rep_ae _),inner_cut (test_ae _) hh.2.2,
    inner_cut (testW_ae _ _) EventuallyEq.rfl,inner_cut (test_ae _) (weight_ae _)]
  refine ⟨test_ibp hh.1 ha _,integral_congr_ae (Eventually.of_forall fun _ => ?_)⟩
  ring

lemma Eigen.cut_min (h : Eigen u κ) {a : ℝ} (ha : rep u a = 0)
    (hl : ∀ w : graph A, κ * ‖J A w‖^2 ≤ ‖w‖^2) :
    ∃ v : graph A, Eigen v κ ∧ rep v = (Ioi a).indicator (rep u) := by
  obtain ⟨v,hj,hd,hm⟩ := h.cut_mem ha
  refine ⟨v,attained hl ?_,?_⟩
  · have he := h v
    rw [graph_inner,hj,hd,hm,cut_inner,cut_inner,cut_inner] at he
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,graph_inner,hj,hd,hm]
    exact he
  · have hc := (rep_cont u).indicator (s := Ioi a) (by simp [ha])
    apply ((rep_cont v).ae_eq_iff_eq volume hc).mp
    apply (rep_ae v).symm.trans
    rw [hj]
    exact cut_ae (rep_ae u) _

lemma Eigen.at_min_nonzero (h : Eigen u κ) (hn : ‖J A u‖ = 1)
    (hl : ∀ w : graph A, κ * ‖J A w‖^2 ≤ ‖w‖^2)
    {V : Line} (hV : Confines V) {d : ℝ} (he : ∀ t, 1+A t^2 = 2 * V t + d)
    (a : ℝ) : rep u a ≠ 0 := by
  intro ha
  obtain ⟨v,hv,hrep⟩ := h.cut_min ha hl
  have hd := (hv.classical.1.differentiable (by decide) a).hasDerivAt
  have h1 : HasDerivWithinAt (rep v) 0 (Iic a) a := by
    apply (hasDerivAt_const a (0:ℝ)).hasDerivWithinAt.congr
    · intro t ht
      rw [hrep,indicator_of_notMem (show t ∉ Ioi a from not_lt.mpr ht)]
    · simp [hrep]
  have h2 : HasDerivWithinAt (rep v) (deriv (rep u) a) (Ici a) a := by
    apply ((h.classical.1.differentiable (by decide) a).hasDerivAt).hasDerivWithinAt.congr
    · intro t ht
      rcases (mem_Ici.mp ht).eq_or_lt with rfl|ht
      · simp [hrep,ha]
      · rw [hrep,indicator_of_mem (show t ∈ Ioi a from ht)]
    · simp [hrep,ha]
  exact (h.mode hn he).1.simple_zero hV ha (((uniqueDiffWithinAt_Ici a).eq_deriv _ h2
    hd.hasDerivWithinAt).trans ((uniqueDiffWithinAt_Iic a).eq_deriv _ hd.hasDerivWithinAt h1))

end Tangential.LineForm

