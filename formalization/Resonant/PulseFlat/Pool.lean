module
public import Resonant.PulseFlat.Region
public import Resonant.Annulus.Prefix
public import Resonant.Annulus.Compact

@[expose] public noncomputable section
namespace Corner.PulseFlat
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}

abbrev Index := Pulse.cubeSet × Pulse.cubeSet

def base (p : Pulses N) (e : Index) := (2:ℝ) • total p e.1.val
def tangent (p : Pulses N) (e : Index) := total p e.2.val

lemma increments (hd : Geometry d) (hl : Label d D) (hr : r < d.r₀)
    (hf : PulseFamily d D U γ r Y p₀) (ht : Terms p₀) (R : ι → Pulse.cubeSet) :
    Increments d (slab d r) (fun e => total p₀ (R e).val) := by
  refine ⟨⟨fun e _ _ => (ht.smooth (R e).2).contDiffAt,?_,?_⟩,?_,?_⟩
  · intro e y hy k
    have he := (hf.2.2.1 _ (R e).2).2.2.1 y hy k
    rw [final_mean,iteratedFDeriv_add_apply ((hd.mean_smooth y hy.1).of_le (by simp))
      ((ht.smooth (R e).2).contDiffAt.of_le (by simp))] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  · intro k
    obtain ⟨C,hC,hb⟩ := (ht.bounded d).2 k
    refine ⟨C,hC,fun e x hx => ?_⟩
    have hu := hb _ ⟨_,(R e).2,rfl⟩ k le_rfl x hx
    simp only [final_mean,add_sub_cancel_left,sub_zero] at hu
    exact hu.le
  · intro e x hx
    have he := (hf.2.2.1 _ (R e).2).2.2.2
      (show x ∈ d.closed \ d.tube D (Ioo 0 r) from ⟨hx.1,fun h => hx.2 (slab_sub hl _ h)⟩)
    rw [final_mean,Pi.add_apply] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  intro e
  simpa only [Annulus.tail,prior,Finset.range_zero,Finset.sum_empty,sub_zero]
    using ht.tail_neumann hd hl hr hf (R e).2 0

lemma pool (hd : Geometry d) (hl : Label d D) (hr : r < d.r₀)
    (hf : PulseFamily d D U γ r Y p₀) (ht : Terms p₀) :
    Increments d (slab d r) (base p₀) ∧ Increments d (slab d r) (tangent p₀) :=
  ⟨(increments hd hl hr hf ht Prod.fst).scale 2,increments hd hl hr hf ht Prod.snd⟩

lemma pulse_decay (hd : Geometry d) (hl : Label d D) (hr : r < d.r₀)
    (hf : PulseFamily d D U γ r Y p₀) (ht : Terms p₀) (T : Collar d) :
    Fast (slab d r) T.ρ 0 (lap (affine (base p₀) (tangent p₀))) := by
  obtain ⟨hp,hq⟩ := pool hd hl hr hf ht
  exact (hp.toFlat.fast hq.toFlat hd (slab_zone hd hr T)).lap


end Corner.PulseFlat
