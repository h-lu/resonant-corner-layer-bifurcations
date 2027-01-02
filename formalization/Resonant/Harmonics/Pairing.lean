module
public import Resonant.Harmonics.Calculus
public import Resonant.Quartic.Inverse

@[expose] public noncomputable section
namespace Corner.Harmonics
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {A B D : ℝ → Wave}
  {d e : ℝ → ℂ} {α β : ℂ} {r : Line}


lemma Amplitude.pair_fixed (ha : Amplitude A) (hf : rapidWave f) :
    Scalar (fun k => bracket f (A k)) := by
  induction ha with
  | wave _ => exact Scalar.const _
  | add a b i j =>
    simp only [Pi.add_apply,Quartic.bracket_add hf (a.rapid _) (b.rapid _)]
    exact i.add j
  | scale h a i =>
    simp_rw [Quartic.bracket_mul hf (a.rapid _)]
    exact h.mul i

lemma Amplitude.pair (ha : Amplitude A) (hb : Amplitude B) :
    Scalar (fun k => bracket (A k) (B k)) := by
  induction ha with
  | wave h => exact hb.pair_fixed h.pulse.rapid
  | @add A D a b i j =>
    have he (k : ℝ) : bracket (A k + D k) (B k) = bracket (A k) (B k) + bracket (D k) (B k) := by
      rw [← Quartic.bracket_conj (hb.rapid _) (add_rapid (a.rapid _) (b.rapid _)),
        Quartic.bracket_add (hb.rapid _) (a.rapid _) (b.rapid _),map_add,
        Quartic.bracket_conj (hb.rapid _) (a.rapid _),Quartic.bracket_conj (hb.rapid _) (b.rapid _)]
    simp only [Pi.add_apply,he]
    exact i.add j
  | @scale d A h a i =>
    have he (k : ℝ) : bracket (d k • A k) (B k) = conj (d k) * bracket (A k) (B k) := by
      rw [← Quartic.bracket_conj (hb.rapid _) (smul_rapid (a.rapid _) _),
        Quartic.bracket_mul (hb.rapid _) (a.rapid _),map_mul,Quartic.bracket_conj (hb.rapid _) (a.rapid _)]
    simp only [he]
    exact h.star.mul i

lemma Scalar.sum {ι : Type*} (s : Finset ι) {a : ι → ℝ → ℂ} (ha : ∀ i ∈ s, Scalar (a i)) :
    Scalar (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Scalar.const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

lemma Amplitude.regular (ha : Amplitude A) (hk : 0 < k) (z x : ℝ) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => A w.1 w.2.1 w.2.2) (k,z,x) := by
  induction ha with
  | wave h => exact h.pulse.rapid.1.contDiffAt.comp _ contDiffAt_snd
  | add _ _ i j => exact i.add j
  | scale h _ i => exact ((h k hk).comp _ contDiffAt_fst).mul i


end Corner.Harmonics
