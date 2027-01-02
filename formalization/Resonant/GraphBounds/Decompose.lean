module
public import Resonant.GraphBounds.Energy
public import Resonant.Flux.Potential

@[expose] public noncomputable section
namespace Corner.GraphBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}


def basic (S : Scale) (M : Cylinder) (h a : ℝ) : Words.Pairing := fun g f =>
  cell 1 1 1 g f + (((h*M.ρ)^2:ℝ):ℂ) * cell 1 2 2 g f -
  (a:ℂ) * bracket g f + ∑ i, ∑ j, cell (Strip.correction S M h i j) i j g f

lemma patch (hd : Valid M h) (S : Scale) (hg : rapidWave g) (hf : rapidWave f) :
    ⟪Meridian.lift S hg,Strip.patch S M h (Meridian.lift S hf)⟫_ℂ / (period:ℂ) =
      ∑ i, ∑ j, cell (Strip.correction S M h i j) i j g f := by
  simp only [Strip.patch,sum_apply,inner_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [entry_pair,cell,part,part,(slot_rep (lifted S hg) i).bracket_eq
    ((hd.corrected S i j).good.rep (slot_rep (lifted S hf) j))]

lemma central (hv : Calibrated v) (hs : S.L.potential = v.lower)
    (hg : rapidWave g) (hf : rapidWave f) (M : Cylinder) (h : ℝ) :
    FlatForm.core S M h hg hf =
      cell 1 1 1 g f + (((h*M.ρ)^2:ℝ):ℂ) * cell 1 2 2 g f +
        2 * cell (wall S 0) 0 0 g f := by
  have hm := lifted S hg
  have hn := lifted S hf
  have he : Flux.potWave v f = (2:ℂ) • (asWave (wall S 0) * f) := by
    funext z x
    simp [Flux.potWave,asWave,GraphBounds.wall,hs,mul_assoc]
  have ht : ⟪rep g,rep (Flux.potWave v f)⟫_ℂ = (period:ℂ) * (2 * cell (wall S 0) 0 0 g f) := by
    rw [(read (mem hg)).scalar (read (Flux.pot_mem hv hf)),he,
      Quartic.bracket_mul hg (show rapidWave (asWave (wall S 0)*f) from (Words.confining S).2 hf)]
    rfl
  rw [FlatForm.core,div_eq_iff period_ne,cell_one,cell_one]
  simp only [Strip.central,add_apply,smul_apply,inner_add_right,inner_scale_right,square_pair,
    Flux.potential_pair hv hs hf,J_lift,ht,hm.z.scalar hn.z,hm.x.scalar hn.x,
    (read (mem hg)).scalar (read (mem hf))]
  change _ = (bracket (dz g) (dz f) + _ * bracket (dx g) (dx f) + _) * _
  simp only [waveJet]
  push_cast
  ring

lemma decompose (hv : Calibrated v) (hd : Valid M h) (hs : S.L.potential = v.lower)
    (hg : rapidWave g) (hf : rapidWave f) (a : ℝ) :
    discrepancy v M h a g f = basic S M h a g f + 2 * cell (wall S 0) 0 0 g f := by
  have he := FlatForm.diff_eq hd hs hg hf
  rw [central hv hs hg hf,patch hd S hg hf] at he
  rw [discrepancy,basic]
  linear_combination he


end Corner.GraphBounds
