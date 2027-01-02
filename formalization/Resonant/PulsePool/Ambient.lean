module
public import Resonant.PulsePool.Common

@[expose] public noncomputable section
namespace Corner.PulsePool
open Set Filter Topology Metric PulseEntry PulseFlat PulseBase PulseIter RefBuild PulseBatch
open PulseMatch Annulus Physical Outside
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {N n k i j l : ℕ} {d a e : Data N} {ν : Normal} {D E' K : Set (E N)}
  {x y : E N} {r s t h γ c b A B C : ℝ} {p : Pulses N} {g : Field N} {U : Family N}
  {Y : Set (Field N)} {e₀ : PulseFlat.Index}
variable (R : Book ν d p)

lemma Book.residual (hd : Geometry d) :
    UniformResidual (wide p d) (fun _ => directions p d) R.refs := by
  intro j l a _
  obtain ⟨B,hB,hb⟩ := together hd fun D hD => (R.each D hD).residual_bound j l a
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,small] with h hb hh e he D hD x hx
  obtain ⟨z,rfl⟩ := coord he
  obtain ⟨C,_,hC,hc⟩ := hb D hD
  apply line_field he
  intro w
  simp only [R.line]
  exact (hc w x hx).mono (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hh.1.le _))

lemma Book.potential (hd : Geometry d) :
    UniformPotential (wide p d) (fun _ => directions p d) R.refs := by
  intro j l
  obtain ⟨B,hB,hb⟩ := together hd fun D hD => (R.each D hD).potential_bound j l
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,small] with h hb hh e he D hD x hx
  obtain ⟨z,rfl⟩ := coord he
  obtain ⟨C,_,hC,hc⟩ := hb D hD
  apply line_field he
  intro w
  simp only [R.line]
  exact (hc w x hx).mono (mul_le_mul hC
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le (neg_le_neg hC)) (Real.rpow_nonneg hh.1.le _) hB.le)

lemma Book.weights (hd : Geometry d) :
    UniformWeights (wide p d) (fun _ => directions p d) R.refs := by
  obtain ⟨a,ha,B,hB,hb⟩ := pair hd fun D hD => (R.each D hD).weight_bound
  refine ⟨a,ha,B,hB,?_⟩
  filter_upwards [hb,small] with h hb hh e he D hD x hx
  obtain ⟨z,rfl⟩ := coord he
  obtain ⟨c,_,C,_,h₁,h₂,hc⟩ := hb D hD
  have ht := zero_le_one.trans (weight_one d hh.1 x)
  constructor
  · rw [R.line]
    exact (sub_le_sub (mul_le_mul_of_nonneg_right h₁ ht) h₂).trans (hc z x hx).1
  intro i hi
  apply line_value he
  intro w
  simp only [R.line]
  exact ((hc w x hx).2 i hi).mono (mul_le_mul_of_nonneg_right h₂ ht)


end Corner.PulsePool
