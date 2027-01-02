module
public import Resonant.Compass.Null
public import Resonant.Ripple.Operators
public import Resonant.Orbit.Potential

@[expose] public noncomputable section
namespace Corner.Words
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}


def along (F : Line) : Wave := fun z _ => (F z : ℂ)

def LinearSize (F : Line) := ContDiff ℝ ∞ F ∧
  ∀ i : ℕ, ∃ C > 0, ∀ z, |iteratedDeriv i F z| ≤ C * (1+|z|)

lemma coord : LinearSize id := by
  refine ⟨contDiff_id,?_⟩
  rintro (_|i)
  · exact ⟨1,one_pos,fun z => by simp⟩
  refine ⟨1,one_pos,fun z => ?_⟩
  rw [iteratedDeriv_succ',show deriv (id : ℝ → ℝ) = (fun _ => 1) from deriv_id'',iteratedDeriv_const]
  split <;> simp
  positivity

lemma wall (S : Scale) : LinearSize S.L.potential := by
  refine ⟨S.L.valid.smooth,?_⟩
  rintro (_|i)
  · obtain ⟨C,hC,hb⟩ := S.L.valid.2.2
    refine ⟨C+1,by positivity,fun z => ?_⟩
    rw [iteratedDeriv_zero]
    rw [abs_le]
    constructor <;> nlinarith [abs_le.mp (hb z), abs_nonneg z]
  obtain ⟨C,hC,hb⟩ := Orbit.potential_bound S.L.valid i
  exact ⟨C,hC,fun z => (hb z).trans (le_mul_of_one_le_right hC.le (by simp))⟩

lemma LinearSize.regular (hF : LinearSize F) :
    ContDiff ℝ ∞ (Function.uncurry (along F)) :=
  Complex.ofRealCLM.contDiff.comp (hF.1.comp contDiff_fst)

lemma LinearSize.bound (hF : LinearSize F) (i : ℕ) :
    ∃ C > 0, ∀ z x : ℝ, ‖iteratedFDeriv ℝ i (Function.uncurry (along F)) (z,x)‖ ≤ C*(1+|z|) := by
  obtain ⟨C,hC,hb⟩ := hF.2 i
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := Complex.ofRealCLM
  refine ⟨‖Q‖*C*‖P‖^i+1,by positivity,fun z x => ?_⟩
  change ‖iteratedFDeriv ℝ i ((Q ∘ F) ∘ P) (z,x)‖ ≤ _
  rw [P.iteratedFDeriv_comp_right (Q.contDiff.comp hF.1) _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (Q.norm_iteratedFDeriv_comp_left hF.1.contDiffAt
    (by simp)) (by positivity)).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb z)
    (norm_nonneg Q)) (by positivity)).trans ?_
  rw [add_mul,one_mul,← mul_assoc ‖Q‖ C,mul_right_comm (‖Q‖ * C)]
  exact le_add_of_nonneg_right (by positivity)

lemma LinearSize.product (hF : LinearSize F) (hf : rapidWave f) : rapidWave (along F * f) := by
  refine ⟨hF.regular.mul hf.1,fun z => (show Function.Periodic (along F z) period from
    fun _ => rfl).mul (hf.2.1 z),fun n j => ?_⟩
  choose C hc hC using hF.bound
  choose D hd hD using bounds hf (j+1)
  let B (i : ℕ) := (n.choose i : ℝ)*C i*D (n-i)
  have hn (i : ℕ) : 0 ≤ B i :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc _).le) (hd _).le
  refine ⟨(∑ i ∈ Finset.range (n+1), B i)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => hn i) one_pos,fun z x => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le hF.regular hf.1 (z,x) (n := n) (by simp))
    (show 0 ≤ (1+|z|)^j by positivity)) ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (le_add_of_nonneg_right zero_le_one)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hC i z x) (by positivity)) (norm_nonneg _)) (by positivity)).trans ?_
  have ht := mul_le_mul_of_nonneg_left (hD (n-i) z x)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose i)) (hc i).le)
  rw [pow_succ] at ht
  unfold B
  linarith only [ht]


end Corner.Words
