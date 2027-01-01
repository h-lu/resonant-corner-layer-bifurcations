module
public import Resonant.Smooth.Unique

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


/-- A function zero on a regular level set has zero differential in
each tangential direction. Only one derivative is needed for the chart. -/
lemma level (hq : ContDiffAt ℝ 1 f x) (hz : f x = 0) (hn : gradient f x ≠ 0)
    (hg : DifferentiableAt ℝ g x) (he : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0)
    (hv : fderiv ℝ f x v = 0) : fderiv ℝ g x v = 0 := by
  let L := fderiv ℝ f x
  let a := (L (gradient f x))⁻¹ • gradient f x
  have ha : L a = 1 := by
    rw [show a = _ • _ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ (grad_dir_pos hn).ne']
  let T := fun y => y + (f y - L (y-x)) • a
  let I := ContinuousLinearEquiv.refl ℝ (E N)
  have h₁ : ContDiffAt ℝ 1 T x :=
    contDiffAt_id.add ((hq.sub (L.contDiff.contDiffAt.comp x
      (contDiffAt_id.sub contDiffAt_const))).smul contDiffAt_const)
  have h₂ : HasFDerivAt T (I : E N →L[ℝ] E N) x := by
    have hl : HasFDerivAt (fun y => L (y-x)) L x := by
      simpa [Function.comp_def] using L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    have hh := (hasFDerivAt_id (𝕜 := ℝ) x).add
      (((hq.differentiableAt (by decide)).hasFDerivAt.sub hl).smul_const a)
    change HasFDerivAt T (ContinuousLinearMap.id ℝ (E N) + (L - L).smulRight a) x at hh
    simpa [I] using hh
  have h₃ : T x = x := by simp [T,hz]
  let U := h₁.localInverse h₂ (by decide)
  have hx : U x = x := by
    have h : U (T x) = x := h₁.localInverse_apply_image h₂ (by decide)
    rwa [h₃] at h
  have hu : HasFDerivAt U (I : E N →L[ℝ] E N) x := by
    have h : HasFDerivAt U (I : E N →L[ℝ] E N) (T x) :=
      (h₁.hasStrictFDerivAt h₂ (by decide)).to_localInverse.hasFDerivAt
    rwa [h₃] at h
  have hr : ∀ᶠ z in 𝓝 x, T (U z) = z := by
    have h : ∀ᶠ z in 𝓝 (T x), T (U z) = z :=
      (h₁.hasStrictFDerivAt h₂ (by decide)).eventually_right_inverse
    rwa [h₃] at h
  let p := fun t : ℝ => x + t • v
  have hp : HasDerivAt p v 0 := by simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hp' : p 0 = x := by simp [p]
  have hdc : HasDerivAt (U ∘ p) v 0 := by
    have h' : HasFDerivAt U (I : E N →L[ℝ] E N) (p 0) := by rwa [hp']
    exact h'.comp_hasDerivAt 0 hp
  have hzero : (U ∘ p) 0 = x := by simp [hp',hx]
  have hγ := (show DifferentiableAt ℝ g ((U ∘ p) 0) by
    rwa [hzero]).hasFDerivAt.comp_hasDerivAt 0 hdc
  have hconst : g ∘ U ∘ p =ᶠ[𝓝 0] fun _ => 0 := by
    have ht := hdc.continuousAt.tendsto
    have ht' := hp.continuousAt.tendsto
    rw [hzero] at ht
    rw [hp'] at ht'
    filter_upwards [ht.eventually he,ht'.eventually hr] with t ht hr
    apply ht
    change f (U (p t)) = 0
    have h := congrArg L hr
    have hv' : L v = 0 := hv
    simp only [T,p,map_add,map_smul,map_sub,smul_eq_mul,ha,hv',mul_zero,add_zero,mul_one] at h
    linarith
  have h := hγ.deriv
  rw [hconst.deriv_eq,deriv_const',hzero] at h
  exact h.symm

def act (F : E N → E N) (g : Field N) (x : E N) := fderiv ℝ g x (F x)

lemma d_act (hg : ContDiffAt ℝ 2 g x) (hF : DifferentiableAt ℝ F x) (v : E N) :
    fderiv ℝ (act F g) x v = fderiv ℝ g x (fderiv ℝ F x v) + Hess g x v (F x) := by
  have h := (hg.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by decide)
  unfold act
  rw [(h.hasFDerivAt.clm_apply hF.hasFDerivAt).fderiv]
  rfl

lemma preserve_at (hd : Geometry d) (hg : ClassicalField d g) (hx : x ∈ frontier d.Ω)
    (hq : ContDiffAt ℝ 2 f x) (hn : gradient f x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ d.Ω ↔ f y < 0)
    (hF : DifferentiableAt ℝ F x) (ht : fderiv ℝ f x (F x) = 0)
    (he : fderiv ℝ F x (gradient f x) = fderiv ℝ (gradient f) x (F x))
    (hv : Outward d.Ω x v) : fderiv ℝ (act F g) x v = 0 := by
  have hz := boundary_zero hd hx hq.continuousAt hs
  have h₁ := hg.1 x (frontier_subset_closure hx)
  have h₂ := hq.gradient_right (by decide : (1:ℕ∞ω)+1 ≤ 2)
  have hi : ∀ᶠ y in 𝓝 x, f y = 0 → act (gradient f) g y = 0 := by
    filter_upwards [hq.eventually (by decide),h₂.continuousAt.eventually_ne hn,hs.eventually_nhds]
      with y hy hy' hs' h
    have hh := tangent hd hg.2 (hy.differentiableAt (by decide)) h hy' hs'
    rw [act,← inner_gradient_left,real_inner_comm,inner_gradient_left]
    exact hh
  have h₃ : ContDiffAt ℝ 1 (act (gradient f) g) x :=
    (h₁.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).clm_apply h₂
  have ha := level (hq.of_le (by decide)) hz hn (h₃.differentiableAt (by decide)) hi ht
  rw [d_act h₁ (h₂.differentiableAt (by decide)),Hess_symm h₁] at ha
  have h₄ : fderiv ℝ (act F g) x (gradient f x) = 0 := by
    rw [d_act h₁ hF,he]; exact ha
  obtain ⟨q,hq',hz',hn',hs',rfl⟩ := hv
  rw [map_smul,smul_eq_mul,← inner_gradient_left,real_inner_comm,inner_gradient_left]
  refine mul_eq_zero_of_right _ (same_tangent (hq'.differentiableAt (by simp))
    (hq.differentiableAt (by decide)) hz' hz hn
    ((hs'.and hs).mono fun _ h => h.1.symm.trans h.2) ?_)
  rw [← inner_gradient_left,real_inner_comm,inner_gradient_left]
  exact h₄

end Corner.Up

