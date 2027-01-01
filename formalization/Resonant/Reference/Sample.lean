module
public import Resonant.Reference.Operator

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}


/-- Evaluation on a fast normal coordinate. -/
def sample (ρ : Field N) (h : ℝ) (Y : E N → Line) (x : E N) := Y x (ρ x / h)

lemma sample_smooth (hr : Smooth O ρ) (hy : Reg O Y) (h : ℝ) : Smooth O (sample ρ h Y) :=
  fun x hx => (hy _ hx _).comp (f := fun z => (z,ρ z / h)) x
    (contDiffAt_id.prodMk ((hr _ hx).div_const _))

lemma sample_partial (hr : Smooth O ρ) (hy : Reg O Y) (hx : x ∈ O) (h : ℝ) (e : E N) :
    df (sample ρ h Y) e x =
      sample ρ h (pd Y e) x + h⁻¹ * df ρ e x * sample ρ h (rd Y 1) x := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (((hr _ hx).differentiableAt (by simp)).hasFDerivAt.const_mul h⁻¹)
  have hh := ((hy x hx (h⁻¹ * ρ x)).differentiableAt (by simp)).hasFDerivAt.comp x ht
  have hd := DFunLike.congr_fun hh.fderiv e
  simp only [inv_mul_eq_div, Function.comp_def, id_eq] at hd
  change df (sample ρ h Y) e x =
    fderiv ℝ (Function.uncurry Y) (x,ρ x/h) (e,h⁻¹ * df ρ e x) at hd
  rw [hd,show (e,h⁻¹*df ρ e x) = (e,0) + (h⁻¹*df ρ e x) • (0,(1:ℝ)) by simp,
    map_add,map_smul,horizontal hy hx,vertical hy hx]
  simp only [sample,rd,iteratedDeriv_one,smul_eq_mul]

lemma sample_second (ho : IsOpen O) (hr : Smooth O ρ) (hy : Reg O Y) (hx : x ∈ O)
    (h : ℝ) (e : E N) :
    df (df (sample ρ h Y) e) e x =
      sample ρ h (pd (pd Y e) e) x +
      h⁻¹ * (df (df ρ e) e x * sample ρ h (rd Y 1) x +
        2 * df ρ e x * sample ρ h (pd (rd Y 1) e) x) +
      (h⁻¹)^2 * (df ρ e x)^2 * sample ρ h (rd Y 2) x := by
  let a := sample ρ h (pd Y e)
  let b := sample ρ h (rd Y 1)
  have he : df (sample ρ h Y) e =ᶠ[𝓝 x] fun z => a z + h⁻¹ * df ρ e z * b z :=
    (ho.eventually_mem hx).mono fun z hz => sample_partial hr hy hz _ _
  have ha : DifferentiableAt ℝ a x := (sample_smooth hr (hy.dir e) h _ hx).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b x := (sample_smooth hr (hy.line 1) h _ hx).differentiableAt (by simp)
  have hc := ((NormalODE.SmoothOn.dir hr e) x hx).differentiableAt (by simp)
  have hi := ha.hasFDerivAt.add ((hc.hasFDerivAt.const_mul h⁻¹).mul hb.hasFDerivAt)
  have ht := (DFunLike.congr_fun he.fderiv_eq e).trans (DFunLike.congr_fun hi.fderiv e)
  change df (df (sample ρ h Y) e) e x = df a e x +
    (h⁻¹ * df ρ e x * df b e x + b x * (h⁻¹ * df (df ρ e) e x)) at ht
  unfold a b at ht
  rw [ht,sample_partial hr (hy.dir e) hx,sample_partial hr (hy.line 1) hx,
    show rd (rd Y 1) 1 = rd Y 2 by rw [rd_succ _ 1,rd_succ,rd_zero]]
  simp only [sample,← hy.commute ho hx e]
  ring


def speedSq (ρ : Field N) (x : E N) := ∑ i : Fin N, (df ρ (axis i) x)^2

lemma lap_axes (hp : ContDiffAt ℝ ∞ p x) :
    Lap p x = ∑ i : Fin N, df (df p (axis i)) (axis i) x := by
  rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  unfold df
  rw [flip_partial hp]
  simp [axis]

lemma sample_lap (ho : IsOpen O) (hr : Smooth O ρ) (hy : Reg O Y) (hx : x ∈ O)
    (h : ℝ) :
    Lap (sample ρ h Y) x =
      sample ρ h (slow Y) x + h⁻¹ * sample ρ h (mixed ρ Y) x +
        (h⁻¹)^2 * speedSq ρ x * sample ρ h (rd Y 2) x := by
  rw [lap_axes (sample_smooth hr hy h x hx)]
  simp only [sample_second ho hr hy hx h,sample,slow,mixed,speedSq,Finset.sum_apply,
    Pi.add_apply,Pi.mul_apply,coeff,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_add]

lemma lap_smooth (hp : Smooth O p) : Smooth O (Lap p) := by
  intro x hx
  have hl : Lap p = fun z => ∑ i : Fin N, fderiv ℝ (fderiv ℝ p) z (axis i) (axis i) := by
    ext z
    rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin N) ℝ)]
    exact Finset.sum_congr rfl fun i _ => by rw [iteratedFDeriv_two_apply]; simp [axis]
  rw [hl]
  exact ContDiffAt.sum fun _ _ =>
    (((((hp x hx).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const)

lemma lap_series {ι : Type} (I : Finset ι) (a : ι → ℝ) (W : ι → Field N)
    (hs : ∀ i ∈ I, ContDiffAt ℝ ∞ (W i) x) :
    Lap (fun z => ∑ i ∈ I, a i * W i z) x = ∑ i ∈ I, a i * Lap (W i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Lap]
  | @insert i I hi ih =>
    have hu : ∀ j ∈ I, ContDiffAt ℝ ∞ (W j) x := fun _ hj => hs _ (Finset.mem_insert_of_mem hj)
    have hg : ContDiffAt ℝ 2 (fun z => ∑ j ∈ I, a j * W j z) x :=
      ContDiffAt.sum fun _ hj => contDiffAt_const.mul ((hu _ hj).of_le (by simp))
    have hw := (hs i (Finset.mem_insert_self ..)).of_le (by simp : (2:ℕ∞ω) ≤ ∞)
    simp only [Finset.sum_insert hi]
    exact ((contDiffAt_const.mul hw).laplacian_add hg).trans
      (congrArg₂ (· + ·) (InnerProductSpace.laplacian_smul (a i) hw) (ih hu))

end Corner.RefBuild
