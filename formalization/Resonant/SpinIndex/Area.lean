module
public import Resonant.SpinIndex.Domain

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

lemma unit : omega 2 = π := by
  rw [omega,Measure.real,EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin,Nat.cast_ofNat,ENNReal.ofReal_one,one_pow,one_mul,Real.sq_sqrt Real.pi_pos.le]
  norm_num [Real.Gamma_add_one, Real.pi_pos.le]

lemma area (hd : Geometry d) (H : Layout d Z M) (ht : M.toroidal = true) :
    (∫ y in TubeChart.image Z, d.κ y ^ (2/3:ℝ) ∂Corner.area 3) = period^2 / M.ρ := by
  have hc : ContDiff ℝ ∞ (surface d Z) := H.smooth.comp inject.contDiff
  have he := TauCeti.integral_image_eq_integral_normDet_fderiv_smul meas
    (fun x _ => hc.differentiable (by simp) x) (fun x _ => injective H ht x)
    (chart H ht) (fun x => d.κ x ^ (2/3:ℝ))
  rw [finrank_euclideanSpace,Fintype.card_fin,domain H] at he
  simp_rw [scaled hd H ht] at he
  rw [setIntegral_const,mass,smul_eq_mul,← mul_div_assoc,mul_one] at he
  rw [Diameter.area_eq,show (3-1:ℕ) = 2 by decide,he]

lemma integrable (hd : Geometry d) (H : Layout d Z M) (ht : M.toroidal = true) :
    IntegrableOn (fun y => d.κ y ^ (2/3:ℝ)) (TubeChart.image Z) (Corner.area 3) := by
  by_contra he
  have hi := area hd H ht
  rw [integral_undef he] at hi
  exact (div_pos (sq_pos_of_pos Meridian.positive) H.model.1).ne hi

lemma main (hd : Geometry d) (hp : Pieces d Γ P₀) (hl : ∀ i, Layout d (P₀ i) (T₀ i))
    (ht : ∀ i, (T₀ i).toroidal = true) (h : ℝ) :
    leading v d Γ h = ∑ i, π*v.a/((T₀ i).ρ*h^2) := by
  have he := integral_iUnion_fintype (fun i => (compact (hl i)).measurableSet)
    hp.2.1 (fun i => integrable hd (hl i) (ht i))
  have hu : Γ = ⋃ i, TubeChart.image (P₀ i) := hp.2.2
  rw [leading,hu]
  simp only [show (3-1:ℕ) = 2 by decide,unit,Nat.cast_ofNat,div_self (two_ne_zero' ℝ),
    Real.rpow_one,he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [area hd (hl i) (ht i),period]
  by_cases hh : h = 0
  · simp [hh]
  have hρ := (hl i).model.1
  field_simp [Real.pi_ne_zero]

end Corner.SpinIndex
