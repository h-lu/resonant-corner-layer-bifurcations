module
public import Resonant.PulsePool.Ambient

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

lemma Book.coefficients (hd : Geometry d) :
    UniformCoefficients (wide p d) (fun _ => directions p d) R.jets := by
  intro l j k
  obtain ⟨B,hB,hb⟩ := collect hd fun D hD => (R.each D hD).coefficients l j k
  refine ⟨B,hB,fun a ha D hD y hy s => ?_⟩
  obtain ⟨z,rfl⟩ := coord ha
  obtain ⟨C,_,hC,hc⟩ := hb D hD
  apply line_field ha
  intro w
  simp only [atLine,datum,Prescription.covNorm_mean]
  exact (hc y hy s).mono (mul_le_mul_of_nonneg_right hC (by positivity))

lemma Book.expansion (hd : Geometry d) :
    UniformExpansion (wide p d) (fun _ => directions p d) R.refs R.jets := by
  intro l i j k
  obtain ⟨B,hB,hb⟩ := together hd fun D hD => (R.each D hD).jet_bound l i j k
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,small] with h hb hh e he D hD y hy s hs
  obtain ⟨z,rfl⟩ := coord he
  obtain ⟨C,_,hC,hc⟩ := hb D hD
  apply line_field he
  intro w
  simp only [R.line]
  simp only [atLine,datum,Prescription.covNorm_mean]
  have ht := hh.1
  exact (hc w y hy s hs).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))

lemma Book.composite (hv : Calibrated ν) (hd : Geometry d) :
    UniformComposite ν (wide p d) (fun _ => directions p d) R.refs R.η R.L.χb R.L.b := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    obtain ⟨B,hB,hb⟩ := together hd fun D hD => (R.each D hD).inner_bound hv i j
    refine ⟨B,hB,?_⟩
    filter_upwards [hb,small] with h hb hh e he D hD y hy r hr
    obtain ⟨z,rfl⟩ := coord he
    obtain ⟨C,_,hC,hc⟩ := hb D hD
    apply line_field he
    intro w
    simp only [R.line]
    simp only [atLine,datum,Prescription.covNorm_mean]
    have ht := hh.1
    exact (hc w y hy r hr).mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))
  · intro i
    obtain ⟨B,hB,hb⟩ := together hd fun D hD => (R.each D hD).wall_bound R.strip i
    refine ⟨B,hB,?_⟩
    filter_upwards [hb,small] with h hb hh e he D hD y hy n hn s hs
    obtain ⟨z,rfl⟩ := coord he
    obtain ⟨C,_,hC,hc⟩ := hb D hD
    apply line_value he
    intro w
    simp only [R.line]
    have ht := hh.1
    exact (hc w y hy n hn s hs).mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))
  intro i
  obtain ⟨B,hB,hb⟩ := together hd fun D hD => (R.each D hD).outer_bound R.strip i
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,small] with h hb hh e he D hD x hx hu
  obtain ⟨z,rfl⟩ := coord he
  obtain ⟨C,_,hC,hc⟩ := hb D hD
  apply line_value he
  intro w
  simp only [R.line]
  have ht := hh.1
  exact (hc w x hx hu).mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity))


end Corner.PulsePool
