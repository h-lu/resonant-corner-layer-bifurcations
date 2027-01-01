module
public import Proofs.Spectrum.Weak
import TauCeti.Topology.ContinuousMap.Ascoli

/-! Local compactness of the embedding with explicit Hölder control and no
smoothness assumption on the weak derivative. -/
@[expose] public noncomputable section
namespace Tangential.LineForm
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

lemma interval_bound (f : H) (x y : ℝ) :
    ‖∫ t in x..y, f t‖ ≤ Real.sqrt |y-x| * ‖f‖ := by
  have hs : volume (uIoc x y) ≠ ⊤ := by simp [Real.volume_uIoc]
  have h := norm_inner_le_norm (𝕜 := ℝ) (indicatorConstLp 2 measurableSet_uIoc hs (1:ℝ)) f
  rw [L2.inner_indicatorConstLp_one, norm_indicatorConstLp (by norm_num) (by norm_num),
    norm_one,one_mul,Measure.real,Real.volume_uIoc,ENNReal.toReal_ofReal (abs_nonneg _)] at h
  norm_num [← Real.sqrt_eq_rpow] at h
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  split <;> simpa using h

variable {A : Weight}

lemma modulus (u : graph A) (hu : ‖u‖ ≤ 1) (x y : ℝ) :
    dist (rep u x) (rep u y) ≤ Real.sqrt (dist x y) := by
  rw [dist_eq_norm,rep_sub,Real.dist_eq]
  exact (interval_bound _ y x).trans (mul_le_of_le_one_right
    (Real.sqrt_nonneg _) ((D_le _).trans hu))

lemma rep_bound (u : graph A) (hu : ‖u‖ ≤ 1) (x : ℝ) : ‖rep u x‖ ≤ 2 := by
  have h1 : ‖∫ t in x..x+1, rep u t‖ ≤ 1 := by
    rw [intervalIntegral.integral_congr_ae (g := ⇑(J A u))
      ((rep_ae u).symm.mono fun _ hx _ => hx)]
    refine (interval_bound _ x _).trans ?_
    simpa using (J_le u).trans hu
  have h2 : ‖∫ t in x..x+1, (rep u x - rep u t)‖ ≤ 1 * |x+1-x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le (by linarith : x ≤ x+1)] at ht
    rw [← dist_eq_norm]
    exact (modulus _ hu x t).trans (Real.sqrt_le_iff.mpr
      ⟨zero_le_one,by rw [Real.dist_eq,abs_le]; constructor <;> linarith [ht.1,ht.2]⟩)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((rep_cont u).intervalIntegrable _ _),intervalIntegral.integral_const,
    add_sub_cancel_left,one_smul,abs_one,one_mul] at h2
  exact (norm_le_norm_sub_add _ _).trans (by linarith)

abbrev UnitBall (A : Weight) := {u : graph A // ‖u‖ ≤ 1}

lemma equi (A : Weight) : Equicontinuous fun i : UnitBall A => rep i.1 := by
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε he
  refine ⟨ε^2,by positivity,fun x y h i => ?_⟩
  exact (modulus _ i.2 _ _).trans_lt (Real.sqrt_lt' he |>.mpr h)

lemma finite_local (A : Weight) (R δ : ℝ) (hd : 0 < δ) :
    ∃ t : Set (UnitBall A), t.Finite ∧ ∀ i : UnitBall A, ∃ j ∈ t,
      ∀ x ∈ Icc (-R) R, dist (rep i.1 x) (rep j.1 x) < δ := by
  have hb (x : ℝ) : TotallyBounded (range fun i : UnitBall A => rep i.1 x) := by
    refine (isCompact_Icc (a := (-2:ℝ)) (b := 2)).totallyBounded.subset ?_
    rintro _ ⟨i,rfl⟩
    exact abs_le.mp (rep_bound _ i.2 x)
  exact ((equi A).equicontinuousOn _).exists_finite_approx_of_isCompact
    isCompact_Icc (fun x _ => hb x) (Metric.dist_mem_uniformity hd)

end Tangential.LineForm

