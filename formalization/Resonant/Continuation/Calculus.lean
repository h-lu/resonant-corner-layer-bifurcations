module
public import Corner.Basic

/-! Calculus for a radial multiplier, at the C² regularity of Lemma 9.2. -/
@[expose] public noncomputable section
namespace Corner.UC
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
set_option autoImplicit false

variable {N : ℕ} {u v : Field N} {x : E N}

def basis (i : Fin N) : E N := EuclideanSpace.single i 1
def coord (y : E N) (i : Fin N) (x : E N) : ℝ := (x-y) i
def D (i : Fin N) (u : Field N) (x : E N) := fderiv ℝ u x (basis i)
def X (y : E N) (u : Field N) (x : E N) := fderiv ℝ u x (x-y)
def M (y : E N) (u : Field N) (x : E N) := X y u x + ((N:ℝ)/2-1)*u x
def radius (y x : E N) := ‖x-y‖^2

lemma coord_smooth (y : E N) (i : Fin N) {k : ℕ∞ω} : ContDiff ℝ k (coord y i) := by
  unfold coord
  fun_prop

lemma dcoord (i : Fin N) (y x : E N) : D i (coord y i) x = 1 := by
  have h := (EuclideanSpace.proj i : E N →L[ℝ] ℝ).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
  change fderiv ℝ ((EuclideanSpace.proj i : E N →L[ℝ] ℝ) ∘ (fun t => id t - y)) x _ = 1
  rw [h.fderiv]
  simp [basis]

lemma d_mul (i : Fin N) (h : DifferentiableAt ℝ u x) (h' : DifferentiableAt ℝ v x) :
    D i (fun z => u z * v z) x = D i u x * v x + u x * D i v x := by
  unfold D
  change fderiv ℝ (u*v) x (basis i) = _
  rw [(h.hasFDerivAt.mul h'.hasFDerivAt).fderiv]
  simp
  ring

lemma dF (i : Fin N) (hu : ContDiffAt ℝ 2 u x) (a : E N) :
    fderiv ℝ (D i u) x a = fderiv ℝ (fderiv ℝ u) x a (basis i) := by
  have h : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by decide : (1:ℕ∞ω) + 1 ≤ 2)).differentiableAt (by decide)
  unfold D
  rw [(h.hasFDerivAt.clm_apply (hasFDerivAt_const (basis i) x)).fderiv]
  simp

lemma lap (hu : ContDiffAt ℝ 2 u x) : Lap u x = ∑ i, D i (D i u) x := by
  rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = fderiv ℝ (D i u) x (basis i)
  rw [dF i hu,iteratedFDeriv_two_apply]
  simp [basis]

lemma lap_congr {v : Field N} (h : u =ᶠ[𝓝 x] v) : Lap u x = Lap v x :=
  (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds

lemma d_smooth (hu : ContDiff ℝ 2 u) (i : Fin N) : ContDiff ℝ 1 (D i u) :=
  (hu.fderiv_right (by decide : (1:ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const

lemma d_cont (hu : ContDiff ℝ 1 u) (i : Fin N) : Continuous (D i u) :=
  (hu.continuous_fderiv (by decide)).clm_apply continuous_const

lemma d_compact (hu : HasCompactSupport u) (i : Fin N) : HasCompactSupport (D i u) :=
  hu.fderiv_apply ℝ (basis i)

lemma lap_cont (hu : ContDiff ℝ 2 u) : Continuous (Lap u) := by
  rw [show Lap u = fun x => ∑ i, D i (D i u) x from funext fun _ => lap hu.contDiffAt]
  exact continuous_finsetSum _ (fun i _ => d_cont (d_smooth hu i) _)

lemma lap_compact (hc : HasCompactSupport u) :
    HasCompactSupport (Lap u) := by
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro x h
  by_contra hx
  have he : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have h₀ (i : Fin N) : D i 0 = (0 : Field N) := by ext; simp [D]
  exact h (by rw [lap_congr he,lap (u := 0) contDiffAt_const]; simp [h₀])

lemma X_sum (u : Field N) (y x : E N) : X y u x = ∑ i, coord y i x * D i u x := by
  have hh : ∑ i, coord y i x • basis i = x-y := by
    simpa [basis,coord] using (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr (x-y)
  have h := congrArg (fderiv ℝ u x) hh
  simpa [D,X] using h.symm

lemma coords_sq (y x : E N) : ∑ i, coord y i x ^ 2 = radius y x := by
  simp [radius,coord,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]

lemma M_smooth (hu : ContDiff ℝ 2 u) (y : E N) : ContDiff ℝ 1 (M y u) :=
  ((hu.fderiv_right (by decide : (1:ℕ∞ω) + 1 ≤ 2)).clm_apply
    (contDiff_id.sub contDiff_const)).add (contDiff_const.mul (hu.of_le (by decide)))

lemma commutation (hu : ContDiff ℝ 2 u) (y : E N) (i : Fin N) (x : E N) :
    D i (M y u) x = X y (D i u) x + (N:ℝ)/2 * D i u x := by
  have hd := (hu.fderiv_right (by decide : (1:ℕ∞ω) + 1 ≤ 2)).differentiable (by decide) x
  have h := hd.hasFDerivAt.clm_apply ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
  have hm := h.add (((hu.differentiable (by decide) x).hasFDerivAt).const_mul ((N:ℝ)/2-1))
  have hs := hu.contDiffAt.isSymmSndFDerivAt (x := x) (by norm_num)
  change fderiv ℝ (M y u) x (basis i) = fderiv ℝ (D i u) x (x-y) + (N:ℝ)/2 * D i u x
  rw [dF i hu.contDiffAt]
  unfold D M X
  erw [hm.fderiv]
  simp only [id_eq,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.id_apply,
    smul_apply,smul_eq_mul]
  rw [hs.eq (basis i) (x-y)]
  ring

lemma X_cont (hu : ContDiff ℝ 1 u) (y : E N) : Continuous (X y u) :=
  (hu.continuous_fderiv (by decide)).clm_apply (continuous_id.sub continuous_const)

lemma X_compact (hu : HasCompactSupport u) (y : E N) : HasCompactSupport (X y u) := by
  apply (hu.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _)
  refine closure_minimal (fun x hx => subset_tsupport _ ?_) (isClosed_tsupport _)
  exact fun h => hx (by simp [X,h])

lemma M_compact (hu : HasCompactSupport u) (y : E N) : HasCompactSupport (M y u) :=
  (X_compact hu y).add (hu.mul_left)

lemma sq_int (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable (fun x => u x ^ 2) := by
  simp only [sq]
  exact (hu.mul hu).integrable_of_hasCompactSupport hc.mul_left

end Corner.UC
