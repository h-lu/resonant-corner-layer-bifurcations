module
public import Corner.Basic

/-! Rigid local coordinates with positive inward direction for each
boundary defining function. The reflection aligning one vector follows
the construction in Tau Ceti's LipschitzDomain/Ball/Basic.lean (Apache-2.0).
Here the initial space is Euclidean and the boundary is an arbitrary
regular level set. -/
@[expose] public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false

abbrev Model (n : ℕ) := WithLp 2 (ℝ × E n)
variable {N n : ℕ}

def axis (n : ℕ) : Model n := WithLp.toLp 2 (1,0)
def vertical (n : ℕ) : Model n →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ (E n)
def horizontal (n : ℕ) : Model n →L[ℝ] E n := WithLp.sndL 2 ℝ ℝ (E n)
def includeH (n : ℕ) : E n →L[ℝ] Model n :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (E n)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ (E n))

@[simp] lemma vertical_apply (z : Model n) : vertical n z = z.fst := rfl
@[simp] lemma horizontal_apply (z : Model n) : horizontal n z = z.snd := rfl
@[simp] lemma axis_fst (n : ℕ) : (axis n).fst = 1 := rfl
@[simp] lemma axis_snd (n : ℕ) : (axis n).snd = 0 := rfl
@[simp] lemma axis_norm (n : ℕ) : ‖axis n‖ = 1 := by simp [axis]
@[simp] lemma includeH_fst (z : E n) : (includeH n z).fst = 0 := rfl
@[simp] lemma includeH_snd (z : E n) : (includeH n z).snd = z := rfl

lemma axis_inner (z : Model n) : ⟪axis n,z⟫ = z.fst := by
  rw [WithLp.prod_inner_apply]
  simp [axis]

lemma ranks (hN : 1 ≤ N) : Module.finrank ℝ (E N) = Module.finrank ℝ (Model (N-1)) := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (E (N-1))).toLinearEquiv.finrank_eq,
    Module.finrank_prod]
  simp only [E,finrank_euclideanSpace_fin,Module.finrank_self]
  omega

def identify (hN : 1 ≤ N) : E N ≃ₗᵢ[ℝ] Model (N-1) :=
  (stdOrthonormalBasis ℝ (E N)).equiv (stdOrthonormalBasis ℝ (Model (N-1)))
    (finCongr (ranks hN))

lemma align (e : E N ≃ₗᵢ[ℝ] Model n) {v : E N} (hv : ‖v‖ = 1) :
    ∃ R : Model n ≃ₗᵢ[ℝ] E N, R (axis n) = v := by
  let u := axis n
  let w := e v
  have he : ‖w‖ = ‖u‖ := by simp [w,u,hv]
  let T := (ℝ ∙ (w-u))ᗮ.reflection
  have ht : T u = w := by
    rw [← Submodule.reflection_sub he, Submodule.reflection_reflection]
  exact ⟨T.trans e.symm, by change e.symm (T u) = v; rw [ht]; exact e.symm_apply_apply _⟩

lemma normalized (e : E N ≃ₗᵢ[ℝ] Model n) {Ω : Set (E N)} {x v : E N}
    (ho : Outward Ω x v) :
    ∃ (A : E N ≃ᵃⁱ[ℝ] Model n) (q : Model n → ℝ), A x = 0 ∧
      A.symm (axis n) = -v + x ∧
      ContDiffAt ℝ ∞ q 0 ∧ q 0 = 0 ∧ HasFDerivAt q (vertical n) 0 ∧
      ∀ᶠ z in 𝓝 (0 : Model n), A.symm z ∈ Ω ↔ 0 < q z := by
  obtain ⟨f,hf,hz,hn,hs,rfl⟩ := ho
  let g := gradient f x
  have hg : 0 < ‖g‖ := norm_pos_iff.mpr hn
  obtain ⟨R,hR⟩ := align e (v := -(‖g‖⁻¹ • g)) (by
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hg),inv_mul_cancel₀ hg.ne'])
  let A := (AffineIsometryEquiv.vaddConst ℝ x).symm.trans R.symm.toAffineIsometryEquiv
  let u (z : Model n) := R z + x
  have he (z : Model n) : A.symm z = u z := by rfl
  have hu : u 0 = x := by simp [u]
  have hd := (R.hasFDerivAt (x := 0)).add_const x
  have hu' : ContDiff ℝ ∞ u := R.toContinuousLinearEquiv.contDiff.add contDiff_const
  let q (z) := -‖g‖⁻¹ * f (u z)
  refine ⟨A,q,by simp [A],by rw [he]; unfold u; rw [hR],
    contDiffAt_const.mul ((hu.symm ▸ hf : ContDiffAt ℝ ∞ f (u 0)).comp 0 hu'.contDiffAt),
    by simp [q,hu,hz],?_,?_⟩
  · have hd' := ((((show ContDiffAt ℝ ∞ f (u 0) by rwa [hu]).differentiableAt
      (by simp)).hasFDerivAt.comp 0 hd).const_mul (-‖g‖⁻¹))
    have he' : (-‖g‖⁻¹) • ((fderiv ℝ f (u 0)).comp
        R.toContinuousLinearEquiv.toContinuousLinearMap) = vertical n := by
      ext z
      rw [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,hu,← inner_gradient_left]
      change -‖g‖⁻¹ * ⟪g,R z⟫ = z.fst
      rw [← axis_inner,← R.inner_map_map,hR,inner_neg_left,real_inner_smul_left]
      ring
    exact he' ▸ hd'
  · have hm : Tendsto u (𝓝 0) (𝓝 x) := hu ▸ (hu'.continuous.tendsto (0 : Model n))
    filter_upwards [hm.eventually hs] with z hz'
    rw [he,hz']
    unfold q
    have h : 0 < ‖g‖⁻¹ := inv_pos.mpr hg
    constructor
    · exact fun h' => mul_pos_of_neg_of_neg (neg_neg_of_pos h) h'
    · exact fun h' => neg_of_mul_pos_right h' (neg_nonpos.mpr h.le)

end Corner.Physical
