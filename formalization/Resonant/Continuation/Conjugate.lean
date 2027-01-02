module
public import Resonant.Continuation.Rellich

/-! Explicit conjugation of the Euclidean Laplacian by an exponential
of a shifted radial quartic. Its derivative is negative in the annulus. -/
@[expose] public noncomputable section
namespace Corner.UC
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
set_option autoImplicit false
variable {N : ℕ} {u : Field N} {k : ℕ∞ω} (y : E N) (b z τ : ℝ)

def gap (y : E N) (b : ℝ) (x : E N) := b - radius y x
def phase (y : E N) (b z : ℝ) (x : E N) := gap y b x ^ 2 - z
def weight (y : E N) (b z τ : ℝ) (x : E N) := Real.exp (τ * phase y b z x)
def speed (y : E N) (b τ : ℝ) (x : E N) := 4*τ*gap y b x
def potential (y : E N) (b τ : ℝ) (x : E N) :=
  16*τ^2*radius y x*gap y b x^2 + 8*τ*(gap y b x - radius y x)

lemma smooth_radius : ContDiff ℝ k (radius y) :=
  (contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)
lemma smooth_gap : ContDiff ℝ k (gap y b) := contDiff_const.sub (smooth_radius y)
lemma smooth_phase : ContDiff ℝ k (phase y b z) :=
  ((smooth_gap y b).pow 2).sub contDiff_const
lemma smooth_weight : ContDiff ℝ k (weight y b z τ) :=
  (contDiff_const.mul (smooth_phase y b z)).exp
lemma smooth_speed : ContDiff ℝ k (speed y b τ) :=
  contDiff_const.mul (smooth_gap y b)
lemma smooth_potential : ContDiff ℝ k (potential y b τ) :=
  ((contDiff_const.mul (smooth_radius y)).mul ((smooth_gap y b).pow _)).add
    (contDiff_const.mul ((smooth_gap y b).sub (smooth_radius y)))

lemma radius_d (x : E N) :
    HasFDerivAt (radius y) (2 • innerSL ℝ (x-y)) x := by
  exact ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq

lemma gap_d (x : E N) :
    HasFDerivAt (gap y b) (-(2 • innerSL ℝ (x-y))) x :=
  (radius_d y x).const_sub b

lemma inner_basis (x : E N) (i : Fin N) : ⟪x-y,basis i⟫ = coord y i x := by
  rw [real_inner_comm]
  simp [basis,coord,EuclideanSpace.inner_single_left]

lemma d_speed (i : Fin N) (x : E N) :
    D i (speed y b τ) x = -8*τ*coord y i x := by
  unfold D speed
  rw [((gap_d y b x).const_mul (4*τ)).fderiv]
  simp only [smul_apply,neg_apply,smul_eq_mul,innerSL_apply_apply,inner_basis,nsmul_eq_mul]
  norm_num
  ring

lemma d_weight (i : Fin N) (x : E N) :
    D i (weight y b z τ) x = -speed y b τ x * coord y i x * weight y b z τ x := by
  have h := ((((gap_d y b x).pow 2).sub_const z).const_mul τ).exp
  unfold D weight phase
  erw [h.fderiv]
  simp only [smul_apply,neg_apply,smul_eq_mul,innerSL_apply_apply,inner_basis,nsmul_eq_mul,speed]
  norm_num
  ring

lemma d_weighted (hu : ContDiff ℝ 2 u) (i : Fin N) :
    D i (weight y b z τ * u) = fun x =>
      weight y b z τ x * D i u x - speed y b τ x * coord y i x * (weight y b z τ * u) x := by
  ext x
  change D i (fun t => weight y b z τ t * u t) x = _
  rw [d_mul i ((smooth_weight y b z τ (k := 2)).differentiable (by decide) x)
    (hu.differentiable (by decide) x),d_weight,Pi.mul_apply]
  ring

lemma d_sub (i : Fin N) {f g : Field N} {x : E N} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    D i (fun t => f t - g t) x = D i f x - D i g x := by
  change fderiv ℝ (f-g) x (basis i) = _
  rw [fderiv_sub hf hg]
  rfl

lemma d2_weighted (hu : ContDiff ℝ 2 u) (i : Fin N) (x : E N) :
    let v := weight y b z τ * u
    weight y b z τ x * D i (D i u) x =
      D i (D i v) x + 2*speed y b τ x * (coord y i x * D i v x) +
      (speed y b τ x ^ 2 - 8*τ)*v x*coord y i x^2 + speed y b τ x*v x := by
  let v := weight y b z τ * u
  have hw := (smooth_weight y b z τ (k := 2)).differentiable (by decide) x
  have hd := (d_smooth hu i).differentiable (by decide) x
  have hv : DifferentiableAt ℝ v x := hw.mul (hu.differentiable (by decide) x)
  have hs := (smooth_speed y b τ (k := 1)).differentiable (by decide) x
  have hc := (coord_smooth (k := 1) y i).differentiable (by decide) x
  have he : D i (D i v) x =
      D i (fun t => weight y b z τ t * D i u t) x -
      D i (fun t => speed y b τ t * coord y i t * v t) x := by
    rw [show D i v = _ from d_weighted y b z τ hu i]
    exact d_sub i (hw.mul hd) ((hs.mul hc).mul hv)
  erw [d_mul i hw hd,d_mul i (hs.mul hc) hv] at he
  change _ = _ - (D i (fun t => speed y b τ t * coord y i t) x * v x +
    speed y b τ x * coord y i x * D i v x) at he
  rw [d_mul i hs hc,d_speed,dcoord,d_weight] at he
  have he' : D i v x = weight y b z τ x * D i u x - speed y b τ x * coord y i x * v x :=
    congrFun (d_weighted y b z τ hu i) x
  dsimp only
  change _ = D i (D i v) x + 2*speed y b τ x * (coord y i x * D i v x) +
      (speed y b τ x ^ 2 - 8*τ)*v x*coord y i x^2 + speed y b τ x*v x
  rw [he,he']
  ring

lemma conjugate (hu : ContDiff ℝ 2 u) (x : E N) :
    let v := weight y b z τ * u
    weight y b z τ x * Lap u x =
      Lap v x + 8*τ*gap y b x * M y v x + potential y b τ x * v x := by
  let v := weight y b z τ * u
  have hv : ContDiff ℝ 2 v := (smooth_weight y b z τ).mul hu
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => d2_weighted y b z τ hu i x)
  change _ = Lap v x + 8*τ*gap y b x * M y v x + potential y b τ x * v x
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,coords_sq,← X_sum] at h
  rw [lap hu.contDiffAt,lap hv.contDiffAt,h]
  unfold M potential speed v
  ring

end Corner.UC
