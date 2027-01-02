module
public import Resonant.RankOne.Tracks
public import Resonant.Scalar.Fading

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


open Corner.Germ
variable {J : ℕ → ℕ} {K H₀ δ p₀ : ℝ} {W : ℝ × ℝ → Field N}

variable {z₀ : ι → X B}

lemma oriented_movement (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (ht : Cost R true τ) (hi : Cost R true (fun i => level B U (I i) (R.h i)))
    (hc : ∀ᶠ i in R.l, Center B U (R.h i) (I i) L A₀ (z₀ i)) :
    Cost R true (fun i => vector B U (I i) (timeH (R.h i) (τ i)) - z₀ i) := by
  let r := fun i => timeH (R.h i) (τ i)
  let P := fun i w => UnitAt B U (r i) (I i) w ∧ 0 ≤ pair B (z₀ i) w
  let W := fun i => if hk : ∃ w, P i w then hk.choose else 0
  have hm := power_window hs he hw ht hi hc
  have hu : ∀ᶠ i in R.l, P i (W i) := by
    filter_upwards [hm] with i h'
    have hk : ∃ w, P i w := orient h'.reg (I i) (z₀ i)
    rw [show W i = hk.choose from dite_eq_left hk]
    exact hk.choose_spec
  refine (movement hs he hw ht hi hc hu).congr ?_
  filter_upwards [hm,hu,R.pos,moment_lower (z' := W) hs he hw ht hi hc hu] with i hm hu hp hh
  have hq := Real.rpow_pos_of_pos hp A₀
  exact congrArg (· - z₀ i) (vector_eq hm (v := W i) ⟨hu.1,(half_pos hq).trans hh⟩)

lemma spectral_center (hb : SpectralBand B U h i L A₀ p₀ c F) :
    Center B U h i L A₀ (vector B U i h) := by
  have hx : |(0:ℝ)| ≤ h^p₀ := by rw [abs_zero]; exact Real.rpow_nonneg hb.band.pos.le _
  have hf := hb.band.frame 0 hx
  have hv := hb.band.rep 0 hx
  have hh := hb.start
  rw [time_zero] at hf hv
  rw [value_zero] at hh
  refine ⟨hf.margin.reg,hf.margin.simple hf.unit.fixed hf.unit.norm,
    hh.2.1.trans_eq (pair_cube hv).symm,?_⟩
  intro j hj
  apply hh.2.2.2 _ (hf.margin.reg.ordered j).1
  intro he
  exact hj ((hf.margin.equal j).mp ((hf.margin.reg.level j).symm.trans he))

def central (B : Base N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ) (w : ℕ × ℝ) :=
  mass B U (J w.1) (H w.1) 0

namespace Prepared
variable (hp : Prepared B U H J L A₀ c)
include hp

lemma centers : ∀ᶠ i in (regime hp.down).l,
    Center B U (H i.1) (J i.1) L A₀ (vector B U (J i.1) (H i.1)) := by
  obtain ⟨_,_,hf⟩ := hp.bands.exists
  exact (short_fst H).eventually (hf.mono fun _ h => spectral_center h)

lemma mass_change : Cost (regime hp.down) true
    (fun i => track H J (mass B U) i - central B U H J i) := by
  obtain ⟨ε,he,hs⟩ := interval B hp.reg
  have hi := at_center hp.down (b₀ := fun j => level B U (J j) (H j))
    (by simpa only [value_zero] using hp.start)
  have hn := center_bound (I := fun w : ℕ × ℝ => J w.1) hs he hp.weights hi hp.centers
  have hm := oriented_movement (I := fun w : ℕ × ℝ => J w.1) hs he hp.weights
    (short_time hp.down) hi hp.centers
  simpa only [track,mass,central,time_zero] using! moment_change hn hm

lemma relative_mass : Cost (regime hp.down) true
    (fun i => central B U H J i / track H J (mass B U) i - 1) := by
  refine (cost_div (neg_cost hp.mass_change) hp.inverse_mass).congr ?_
  filter_upwards [hp.bounds.positive] with i hi
  change central B U H J i / track H J (mass B U) i - 1 =
    -(track H J (mass B U) i - central B U H J i) / track H J (mass B U) i
  field_simp
  ring
end Prepared

end Corner.RankOne
