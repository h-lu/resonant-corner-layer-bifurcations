module
public import Resonant.PlaneIndex.Sum
public import Resonant.ChartMeasure.Rectangle

@[expose] public noncomputable section
namespace Corner.SpinIndex
open Set Filter Topology MeasureTheory JetPull OrthogonalTube TubeChart
open scoped Classical ContDiff Real RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 470000
open ModeRank (amount grid)
variable {v : Normal} {M : Cylinder} {r i n : ℕ} {d : Data 3} {Γ : Set (E 3)}
  {h x φ ρ a b : ℝ} {U Y : Family 3} {Z : ℝ → ℝ → E 3} {s : E 2}
  {f : Revolution} {g : Placement} {T₀ : Fin r → Cylinder} {P₀ : Feet 3 r}
  {S : Fin r → Levels} {F : Fin r → Traveling}

def inject : E 2 →L[ℝ] Slot :=
  (0:E 2 →L[ℝ] ℝ).prod ((EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1))

lemma inject_apply (s : E 2) : inject s = (0,s 0,s 1) := rfl

def surface (d : Data 3) (Z : ℝ → ℝ → E 3) := tube d Z ∘ inject

lemma surface_apply (d : Data 3) (Z : ℝ → ℝ → E 3) (s : E 2) :
    surface d Z s = Z (s 0) (s 1) := by simp [surface,tube,inject_apply,Data.atR]

lemma jac (H : Layout d Z M) (ht : M.toroidal = true) (s : E 2) :
    (fderiv ℝ (surface d Z) s).toLinearMap.normDet = (M.a (s 0))^2 / M.ρ := by
  have hb := (H.model.2.2.2.2.2.1 (s 0)).1
  have hr := H.regular (inject s) (by simpa [inject_apply,Cylinder.b] using hb)
    (by simp [inject_apply,H.frame.zero_c])
  unfold OrthogonalTube.Regular at hr
  rw [ht] at hr
  have hρ := H.model.1
  apply (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (by positivity)).mp
  have hg := (fderiv ℝ (surface d Z) s).toLinearMap.normDet_sq_eq_det_gram
    (EuclideanSpace.basisFun (Fin 2) ℝ)
  rw [RCLike.ofReal_real_eq_id,id_eq,Matrix.det_fin_two] at hg
  rw [hg]
  have he : fderiv ℝ (surface d Z) s = (fderiv ℝ (tube d Z) (inject s)).comp inject := by
    rw [surface,fderiv_comp _ (H.smooth.differentiable (by simp) _) inject.differentiableAt,
      ContinuousLinearMap.fderiv]
  have hx : fderiv ℝ (surface d Z) s (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      D T (tube d Z) (inject s) := by simp [he,D,T,inject]
  have hy : fderiv ℝ (surface d Z) s (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      D OrthogonalTube.P (tube d Z) (inject s) := by simp [he,D,OrthogonalTube.P,inject]
  simp only [Matrix.gram_apply,ContinuousLinearMap.coe_coe,hx,hy,
    hr.ww,hr.uu,hr.wu,ite_true,zero_mul,sub_zero]
  simp [rate,CylinderOp.speed,radius,inject_apply,H.frame.zero_c,Cylinder.b]
  ring

lemma injective (H : Layout d Z M) (ht : M.toroidal = true) (s : E 2) :
    Function.Injective (fderiv ℝ (surface d Z) s) := by
  change Function.Injective (fderiv ℝ (surface d Z) s).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  by_contra hn
  have hz := LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hn
  rw [jac H ht] at hz
  exact (div_pos (sq_pos_of_pos (H.model.2.2.2.2.2.1 (s 0)).1) H.model.1).ne' hz

lemma scaled (hd : Geometry d) (H : Layout d Z M) (ht : M.toroidal = true) (s : E 2) :
    (fderiv ℝ (surface d Z) s).toLinearMap.normDet •
      d.κ (surface d Z s) ^ (2/3:ℝ) = 1 / M.ρ := by
  have hκ := hd.positive _ (H.mem (s 0) (s 1))
  rw [smul_eq_mul,jac H ht,surface_apply,div_mul_eq_mul_div,H.scale,
    ← Real.rpow_mul_natCast hκ.le,← Real.rpow_add hκ]
  norm_num

end Corner.SpinIndex
