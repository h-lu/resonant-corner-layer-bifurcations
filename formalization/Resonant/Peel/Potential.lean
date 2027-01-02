module
public import Resonant.Peel.Leading

@[expose] public noncomputable section
namespace Corner.Peel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Shear Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point} {A : ℕ → Strip.Field} {l : ℤ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}
open Envelope
variable {Y : Coeff 2}


def profile (M : Cylinder) (Y : Coeff 2) (n : ℕ) : Strip.Field :=
  fun p => 2 * Y n (M.γ p.2) (M.a p.2*p.1)

lemma geom (H : Strip.Frame M) (n : ℕ) :
    Shear.Poly (fun q => (Real.sqrt (1+stretch M q^2))^n) := by
  have ht : Shear.Poly (stretch M) := (Shear.a_poly H).mul Shear.Poly.space
  refine Shear.dominated (((Shear.Poly.const 1).add (ht.pow 2)).pow n)
    (Eventually.of_forall fun q => ?_)
  rw [abs_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [sq_nonneg (stretch M q),sq_nonneg (stretch M q ^ 2)]

lemma approx (hD : Label d₁ D) (hm : PlaneModel v d₁ D M)
    (hs : Summed v M d₁ d₁.surface U (fun x _ => M.γ x))
    (hy : Corner.Expansion v d₁ d₁.surface U Y) (n : ℕ) :
    ∃ e, Shear.Poly e ∧ ∀ᶠ q in Band.limit,
      Strip.pot M q.h q.p = sample (profile M Y) (n+1) q + q.h^(n+1) * e q := by
  let H := Strip.frame hm.1
  obtain ⟨C,hC,h₁⟩ := hy.2.2.2 n 0 0 0
  obtain ⟨B,hB,h₂⟩ := hs.2 0 0 (↑(n+1:ℕ)) (by positivity)
  let diff := fun q : Point => Strip.pot M q.h q.p - sample (profile M Y) (n+1) q
  refine ⟨fun q => diff q / q.h^(n+1),Shear.dominated ((Shear.Poly.const B).add
    ((Shear.Poly.const C).mul (geom H (n+2)))) ?_,?_⟩
  · filter_upwards [Band.pos,Band.tend.eventually h₁,Band.tend.eventually h₂,fit H] with q hp h₃ h₄ hf
    have hx : M.γ q.p.2 ∈ d₁.surface := hD.1 (hm.2.2.2.1 ▸ mem_range_self _)
    have he : |Strip.pot M q.h q.p - actual M d₁ U q| ≤ B*q.h^(n+1) := by
      simpa only [logD,norm_iteratedFDeriv_zero,iteratedDeriv_zero,Real.exp_zero,mul_one,one_mul,
        Real.norm_eq_abs,Real.rpow_natCast,Strip.pot,actual,stretch,mul_assoc] using h₄ _ q.inside q.p.2 0
    have ha : |actual M d₁ U q - sample (profile M Y) (n+1) q| ≤
        C*q.h^(n+1) * (Real.sqrt (1+stretch M q^2))^(n+2) := by
      have hi := h₃ _ hx _ hf
      have heq : sample (profile M Y) (n+1) q =
          2 * ∑ i ∈ Finset.range (n+1), q.h^i * Y i (M.γ q.p.2) (stretch M q) := by
        simp only [sample,profile,stretch,Finset.mul_sum,mul_left_comm (2:ℝ)]
      rw [heq]
      simpa only [actual,covNorm,cov,iteratedDeriv_zero,logD,Real.exp_zero,mul_one,
        Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs,jetError] using hi
    rw [abs_div,abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _)]
    exact (abs_sub_le _ (actual M d₁ U q) _).trans ((add_le_add he ha).trans_eq (by ring))
  filter_upwards [Band.pos] with q hp
  rw [mul_div_cancel₀ _ (pow_pos hp _).ne']
  unfold diff
  ring


end Corner.Peel
