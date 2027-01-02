module
public import Resonant.Shear.Rows

@[expose] public noncomputable section
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}


lemma dominated (hw : Poly w) (hu : ∀ᶠ q in Band.limit, |u q| ≤ w q) : Poly u := by
  obtain ⟨n,hn⟩ := hw
  refine ⟨n,IsBigO.trans (g := w) ?_ hn⟩
  apply IsBigO.of_bound 1
  filter_upwards [hu] with q hq
  rw [one_mul]
  exact hq.trans (le_abs_self _)

lemma scaled_error (hw : Poly w) (hu : ∀ᶠ q in Band.limit, |u q| ≤ q.h^2 * w q) :
    ∃ e, Poly e ∧ ∀ᶠ q in Band.limit, u q = q.h^2 * e q := by
  refine ⟨fun q => u q / q.h^2,dominated hw ?_,?_⟩
  · filter_upwards [Band.pos,hu] with q hp hq
    rw [abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀' (sq_pos_of_pos hp)]
    exact hq
  filter_upwards [Band.pos] with q hp
  rw [mul_div_cancel₀ _ (sq_pos_of_pos hp).ne']

lemma a_poly (H : Strip.Frame M) : Poly (fun q => M.a q.p.2) :=
  Poly.bdd (a_bound H)

lemma first_poly (hm : ModelSmooth M) : Poly (fun q => M.first q.p.1 q.p.2) := by
  obtain ⟨C,_,he⟩ := hm.2.2.2.2.2.2.2.2.1
  exact dominated ((Poly.const C).mul ((Poly.const 1).add (Poly.space.pow 2)))
    (Eventually.of_forall fun q => he _ _)

lemma stretch_poly (H : Strip.Frame M) :
    Poly (fun q => (Real.sqrt (1+stretch M q^2))^3) := by
  have ht : Poly (stretch M) := (a_poly H).mul Poly.space
  refine dominated (((Poly.const 1).add (ht.pow 2)).pow 3) (Eventually.of_forall fun q => ?_)
  rw [abs_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  constructor <;> nlinarith [sq_nonneg (stretch M q),sq_nonneg (stretch M q ^ 2)]

variable {d₀ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}

lemma model_error (hs : Summed v M d₀ d₀.surface U (fun x _ => M.γ x)) :
    ∃ e, Poly e ∧ ∀ᶠ q in Band.limit, pot M q.h q.p - actual M d₀ U q = q.h^2 * e q := by
  obtain ⟨C,hC,hb⟩ := hs.2 0 0 2 two_pos
  apply scaled_error (Poly.const C)
  filter_upwards [tend.eventually hb] with q hq
  have ht := hq _ q.inside q.p.2 0
  rw [mul_comm]
  simpa only [logD,norm_iteratedFDeriv_zero,iteratedDeriv_zero,Real.exp_zero,mul_one,one_mul,
    Real.norm_eq_abs,Real.rpow_two,pot,actual,stretch,mul_assoc] using ht


end Corner.Shear
