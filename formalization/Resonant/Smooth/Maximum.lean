module
public import TauCeti.Analysis.Calculus.DerivativeTest
public import Resonant.Smooth.Glue

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


lemma lap_nonpos (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) : Lap f x ≤ 0 := by
  rw [lap_hess]
  refine Finset.sum_nonpos fun i _ => ?_
  let v := standard (N := N) i
  let p := fun t : ℝ => x + t • v
  have hp (t) : HasDerivAt p v t := by
    simpa [p] using ((hasDerivAt_id' t).smul_const v).const_add x
  have h0 : p 0 = x := by simp [p]
  have hh : IsLocalMax (f ∘ p) 0 := by
    have h : IsLocalMax f (p 0) := by rwa [h0]
    exact (hp 0).continuousAt.eventually h
  have ht := (hp 0).continuousAt.tendsto
  rw [h0] at ht
  have he : deriv (f ∘ p) =ᶠ[𝓝 0] D f v ∘ p := by
    filter_upwards [ht.eventually (hf.eventually (by decide))] with t ht
    exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hp t)).deriv
  have hd : ContDiffAt ℝ 1 (D f v) (p 0) := h0.symm ▸ D_smooth hf _
  have h := deriv_deriv_nonpos_of_isLocalMax (show ContinuousAt (f ∘ p) 0 by
    exact ((show ContDiffAt ℝ 2 f (p 0) by rwa [h0]).continuousAt.comp (hp 0).continuousAt)) hh
  rw [he.deriv_eq,((hd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
    (hp 0)).deriv,h0,D_deriv hf] at h
  exact h

lemma boundary_zero (hd : Geometry d) (hx : x ∈ frontier d.Ω)
    (hf : ContinuousAt f x) (hs : ∀ᶠ y in 𝓝 x, y ∈ d.Ω ↔ f y < 0) : f x = 0 := by
  refine le_antisymm ?_ (not_lt.mp (mt hs.self_of_nhds.mpr (hd.isOpen.frontier_eq ▸ hx).2))
  by_contra! h
  have hne : ∀ᶠ y in 𝓝 x, y ∉ d.Ω := by
    filter_upwards [hs,hf.eventually (Ioi_mem_nhds h)] with y hy hy' h'
    exact (hy.mp h').not_ge (le_of_lt hy')
  exact (mem_closure_iff_frequently.mp (frontier_subset_closure hx)) hne

lemma localize {T : E N → Prop} (h : ∀ᶠ y in 𝓝 x, T y) :
    ∃ b : Field N, ContDiff ℝ ∞ b ∧ b =ᶠ[𝓝 x] 1 ∧ ∀ y ∈ tsupport b, T y := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump x := ⟨r/4,r/2,by linarith,by linarith⟩
  refine ⟨b,b.contDiff,b.eventuallyEq_one,fun y hy => hs ?_⟩
  rw [b.tsupport_eq] at hy
  exact closedBall_subset_ball (show r/2 < r by linarith) hy

lemma barrier (hd : Geometry d) (hx : x ∈ frontier d.Ω) :
    ∃ b : Field N, ContDiff ℝ 2 b ∧ (∀ y ∈ frontier d.Ω, b y = 0) ∧
      (∀ᶠ y in 𝓝 x, y ∈ d.Ω ↔ b y < 0) ∧ gradient b x ≠ 0 ∧
      ∀ g, Neumann d g → fderiv ℝ g x (gradient b x) = 0 := by
  obtain ⟨v,hv⟩ := hd.domain.2.2.2 x hx
  obtain ⟨q,hq,hz,hn,hs,rfl⟩ := hv
  have ht := (hq.of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)).eventually (by decide)
  obtain ⟨b,hb,hb',hc⟩ := localize (ht.and hs.eventually_nhds)
  have he : b*q =ᶠ[𝓝 x] q := by
    filter_upwards [hb'] with y hy
    simp [hy]
  have hG : gradient (b*q) x = gradient q x := by
    unfold gradient; rw [he.fderiv_eq]
  refine ⟨b*q,?_,?_,(he.and hs).mono fun _ h => by rw [h.1]; exact h.2,hG ▸ hn,?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport b
    · exact (hb.contDiffAt.of_le (by simp)).mul (hc y hy).1
    · apply (show ContDiffAt ℝ 2 (0:Field N) y from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [hz]
  · intro y hy
    by_cases h : b y = 0
    · simp [h]
    have hh := hc y (subset_tsupport _ h)
    simp [boundary_zero hd hy hh.1.continuousAt hh.2]
  · intro g hg
    rw [hG]
    have hh := hg x hx _ ⟨q,hq,hz,hn,hs,rfl⟩
    rw [map_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hn))

lemma inward_improves (hb : DifferentiableAt ℝ g x)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ g y < 0) (hz : g x = 0) (hn : gradient g x ≠ 0)
    (hf : DifferentiableAt ℝ f x) (hd : fderiv ℝ f x (gradient g x) < 0) :
    ∃ y ∈ Ω, f x < f y := by
  let v := gradient g x
  have ht := (shift_limit x v).mono_left (nhdsWithin_le_nhds (s := Iio 0))
  have hm := (hb.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE _)
  have hk := (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE _)
  obtain ⟨t,ht',he,hl,hl'⟩ := ((eventually_mem_nhdsWithin (s := Iio (0:ℝ)) (a := 0)).and
    ((ht.eventually hs).and ((hm.eventually (Ioi_mem_nhds (grad_dir_pos hn))).and
      (hk.eventually (Iio_mem_nhds hd))))).exists
  have hneg : t < 0 := ht'
  simp only [smul_eq_mul,hz,sub_zero] at hl hl'
  refine ⟨x+t • v,he.mpr ?_,?_⟩
  · by_contra! h
    exact (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hneg.le) h).not_gt hl
  · by_contra! h
    exact (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hneg.le) (sub_nonpos.mpr h)).not_gt hl'

end Corner.Up

