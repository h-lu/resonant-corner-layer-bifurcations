module
public import Resonant.Flatten.Seam

/-! Shrinking the inverse function chart while keeping all coefficient
estimates on the closed auxiliary ball. -/
public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {s : ℝ} {V f : Field N} {Ω : Set (E N)} {F Φ : E N → E N}
variable {a : E N} {q : Field N}

lemma inverse_chart (hf : ContDiffAt ℝ 3 F a) (hz : F a = 0)
    (hd : HasFDerivAt F (ContinuousLinearMap.id ℝ _) a) :
    ∃ Φ : E N → E N, Φ 0 = a ∧ ContDiffAt ℝ 3 Φ 0 ∧
      HasFDerivAt Φ (ContinuousLinearMap.id ℝ _) 0 ∧
      F ∘ Φ =ᶠ[𝓝 0] id ∧ Φ ∘ F =ᶠ[𝓝 a] id := by
  let I := ContinuousLinearEquiv.refl ℝ (E N)
  have hd' : HasFDerivAt F (I : E N →L[ℝ] E N) a := hd
  have hne : (3:ℕ∞ω) ≠ 0 := by decide
  let G := hf.localInverse hd' hne
  have h := hf.hasStrictFDerivAt hd' hne
  have hG₀ : G (F a) = a := hf.localInverse_apply_image hd' hne
  have hG : ContDiffAt ℝ 3 G (F a) := hf.to_localInverse hd' hne
  have hG' : HasFDerivAt G (ContinuousLinearMap.id ℝ _) (F a) := h.to_localInverse.hasFDerivAt
  have hr : F ∘ G =ᶠ[𝓝 (F a)] id := h.eventually_right_inverse
  rw [hz] at hG₀ hG hG' hr
  exact ⟨G,hG₀,hG,hG',hr,h.eventually_left_inverse⟩

lemma near_chart (hf : ContDiffAt ℝ 3 F (Φ 0)) (h : ContDiffAt ℝ 3 Φ 0)
    (hd : HasFDerivAt F (ContinuousLinearMap.id ℝ _) (Φ 0))
    (h' : HasFDerivAt Φ (ContinuousLinearMap.id ℝ _) 0) :
    ∀ᶠ x in 𝓝 (0 : E N), 1/2 ≤ jac Φ x ∧ ‖tensor F Φ x - euclid N‖ ≤ 1/2 := by
  have hp : 0 < jac Φ 0 := by rw [jac_id h']; norm_num
  have hc : ∀ᶠ x in 𝓝 0, tensor F Φ x ∈ ball (tensor F Φ 0) (1/2) :=
    (tensor_smooth h hf hp).continuousAt (ball_mem_nhds _ (by norm_num))
  rw [tensor_id h' hd] at hc
  have hj : 1/2 < jac Φ 0 := by rw [jac_id h']; norm_num
  filter_upwards [(jac_smooth h hp).continuousAt.eventually (lt_mem_nhds hj),
    hc] with x hx hy
  have hh := Metric.mem_ball.mp hy
  exact ⟨hx.le,le_trans (dist_eq_norm (tensor F Φ x) (euclid N)).ge hh.le⟩


lemma local_chart (hv : Outward Ω a v) (hV : ContDiffAt ℝ 1 V a) :
    ∃ r > 0, ∃ F Φ : E N → E N, Φ 0 = a ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ _) a ∧ Chart Ω (-v) r F Φ ∧
      SmoothPatch (-v) r (tensor F Φ) (mass Φ V) ∧ ContinuousOn (V ∘ Φ) (ball 0 r) := by
  obtain ⟨he,q,hq,hz,hg,hs⟩ := normalize hv
  have hn : gradient q a ≠ 0 := hg.symm ▸ unit_ne he
  let F := align a (-v) q
  have hf : ContDiffAt ℝ 3 F a := align_smooth _ _ hq hn
  have hd := align_id he hq hz hg
  obtain ⟨Φ,hΦ,hc,hc',hr,hl⟩ := inverse_chart hf (align_origin _ hz) hd
  have ht : Tendsto Φ (𝓝 0) (𝓝 a) := by simpa only [hΦ] using hc.continuousAt.tendsto
  have hnear := near_chart (F := F) (by rwa [hΦ]) hc (by rwa [hΦ]) hc'
  have hne := (hq.gradient_right (by decide : (1 : ℕ∞ω) + 1 ≤ 4)).continuousAt.eventually_ne hn
  obtain ⟨r,hp,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hc.eventually (by decide)).and (hr.eventually_nhds.and ((ht.eventually hl.eventually_nhds).and
      ((ht.eventually (hq.eventually (by decide))).and ((ht.eventually hne).and ((ht.eventually hs).and
        ((ht.eventually (hV.eventually (by decide))).and hnear)))))))
  have hq' (x) (hx : x ∈ closedBall 0 r) := (hball hx).2.2.2.1
  have hn' (x) (hx : x ∈ closedBall 0 r) := (hball hx).2.2.2.2.1
  have hF (x) (hx : x ∈ closedBall 0 r) : ContDiffAt ℝ 3 F (Φ x) :=
    align_smooth _ _ (hq' x hx) (hn' x hx)
  have hV' (x) (hx : x ∈ closedBall 0 r) := (hball hx).2.2.2.2.2.2.1
  have hJ (x) (hx : x ∈ closedBall 0 r) := (hball hx).2.2.2.2.2.2.2
  have hpos (x) (hx : x ∈ closedBall 0 r) : 0 < jac Φ x := lt_of_lt_of_le (by norm_num) (hJ x hx).1
  have ha (x) (hx : x ∈ ball 0 r) : height (-v) x = q (Φ x) := by
    have hh : F (Φ x) = x := (hball (ball_subset_closedBall hx)).2.1.self_of_nhds
    exact (congrArg (height (-v)) hh.symm).trans (align_height he a q (Φ x))
  refine ⟨r,hp,F,Φ,hΦ,hd,⟨he,hF,fun _ hx => (hball hx).1,fun _ hx => (hball hx).2.1,
    fun _ hx => (hball hx).2.2.1,fun _ hx => (hJ _ hx).1,?_⟩,
    ⟨he,fun x hx => tensor_smooth (hball hx).1 (hF x hx) (hpos x hx),
    fun x hx => mass_smooth (hball hx).1 (hV' x hx) (hpos x hx),?_,
    fun x _ => tensor_symm F Φ x,fun _ hx => (hJ _ (ball_subset_closedBall hx)).2⟩,?_⟩
  · intro x hx
    rw [ha x hx]
    exact (hball (ball_subset_closedBall hx)).2.2.2.2.2.1
  · intro x hx h
    have hb := ball_subset_closedBall hx
    obtain ⟨t,hd'⟩ := align_seam a he (hq' x hb) ((ha x hx).symm.trans h) (hn' x hb)
    exact seam he h hd'
  · intro x hx
    have hb := ball_subset_closedBall hx
    exact ((hV' x hb).continuousAt.comp (hball hb).1.continuousAt).continuousWithinAt

end Corner.Flatten
