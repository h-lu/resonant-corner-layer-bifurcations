module
public import Resonant.LogMask.Cut
public import Resonant.Locality.Laplacian

@[expose] public noncomputable section
namespace Corner.LogMask
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster Away Isolate Locality
variable {N k n m : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {x y : E N}
    {f g u w φ : Field N} {U : Family N} {v : Normal} {β : Weight B}
    {a b c h r t s A C K L ε : ℝ} {ι : Type} {R : Regime ι}
    {Y : ι → Field N} {V : ι → X B} {ℓ : ι → ℝ}
open LogTail Outside
variable {χ : Line} {T : Collar d} {G : ι → Field N} {W : ι → X B} {δ : ι → ℝ}

open RankOne
def defect (β : Weight B) (U : Family N) (h b : ℝ) (f : Field N) :=
  fun x => LogTail.shifted β U h b x * f x - h^2 * Lap f x

lemma defect_eq (β : Weight B) (U : Family N) (hh : 0 < h) (b : ℝ)
    (f : Field N) (hx : x ∈ B.d.closed) :
    (β.field x)^2 * defect β U h b f x = Tphys B.d U β.field h f x - b * f x := by
  have hb := β.pos _ hx
  unfold defect LogTail.shifted Tphys P Lin Z
  field_simp
  ring

lemma difference (ht : Crossing.At B U h)
    (hm : WMode B.d U β.field (density N) h b u) (hg : Smooth B.d.closed g)
    (he : Same B.d u g) (hf : Smooth B.d.closed f) (hx : x ∈ B.d.Ω) :
    defect β U h b f x = LogTail.shifted β U h b x * (f-g) x - h^2 * Lap (f-g) x := by
  have h₀ := subset_closure hx
  have hu : u =ᶠ[𝓝 x] g := (B.ok.isOpen.eventually_mem hx).mono fun _ hi => he (subset_closure hi)
  have hl : Lap u x = Lap g x := by
    simp only [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin N) ℝ),(hu.iteratedFDeriv ℝ 2).eq_of_nhds]
  have h₁ := equation ht hm h₀
  rw [hl,hu.eq_of_nhds] at h₁
  have h₂ : Lap (f-g) x = Lap f x - Lap g x :=
    ((hf _ h₀).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).laplacian_sub ((hg _ h₀).of_le (by simp))
  rw [defect,Pi.sub_apply,h₂]
  linarith

lemma potential (E : Setting β U (density N)) (hl : Cost R false ℓ) :
    Cost (onSet R B.d.Ω) false (eval (fun i => LogTail.shifted β U (R.h i) (ℓ i))) := by
  let G := fun i => R.h i ^ 2 • Crossing.potential B U (R.h i) - ℓ i • β.density
  have hg : Cost R false G := ((E.potential_cost R).smul (Cost.pow R 2)).sub
    ((Cost.const R β.density).smul hl)
  refine point_cost subset_closure ?_ hg
  filter_upwards [E.regular R] with i ht x
  unfold G
  rw [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.smul_apply,← ht.eval,β.den,
    smul_eq_mul,smul_eq_mul,Crossing.scalarPot,LogTail.shifted,mul_div_cancel₀ _ (pow_ne_zero 2 ht.pos.ne')]
  ring

lemma laplacian (he : Spatial R true d 2 Y) :
    Cost (onSet R d.Ω) true (eval (Lap ∘ Y)) := by
  have ht : Tendsto (fun i => (N:ℝ)*R.h i) R.l (𝓝 0) := by
    simpa using R.zero.const_mul (N:ℝ)
  intro K
  apply on_iff.mpr
  filter_upwards [he.flat (K+1),R.pos,ht.eventually (Iic_mem_nhds zero_lt_one)]
    with i hi hp hh x hx
  refine (lap_norm (Y i) x).trans ((mul_le_mul_of_nonneg_left (hi x (subset_closure hx))
    (Nat.cast_nonneg N)).trans ?_)
  change (N:ℝ) * R.h i ^ (K+1) ≤ R.h i ^ K
  rw [Real.rpow_add_one hp.ne',mul_left_comm]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) hh

end Corner.LogMask
