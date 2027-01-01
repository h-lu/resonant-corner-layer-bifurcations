module
public import Resonant.Words.Rule

@[expose] public noncomputable section
namespace Corner.Words
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}


abbrev Pairing := Wave → Wave → ℂ

def cell (P : Strip.Field) (I J : Axis) : Pairing :=
  fun g f => bracket (part I g) (asWave P * part J f)

def comm (d : Letter) (T : Pairing) : Pairing :=
  fun g f => T (gen d g) f + T g (gen d f)

lemma cell_one (I J : Axis) (f g : Wave) :
    cell 1 I J g f = bracket (part I g) (part J f) := by
  rw [cell,show asWave (1 : Strip.Field) = 1 by funext z x; simp [asWave],one_mul]

lemma comm_cell (hP : Multiplier P) (d : Letter) (I J : Axis)
    (hg : rapidWave g) (hf : rapidWave f) :
    comm d (cell P I J) g f =
      conj (defect d I) * cell P 0 J g f + defect d J * cell P I 0 g f -
        cell (slope d P) I J g f := by
  have hr := part_rapid I hg
  have hs := part_rapid J hf
  have hu := hP.2 hs
  have hw := hP.2 (gen_rapid d hs)
  have he := skew d hr hu
  rw [leibniz hP.1 d hs,Quartic.bracket_add hr ((hP.slope' d).2 hs) hw] at he
  rw [comm,cell,cell,part_gen hg,part_gen hf,
    Compass.left_add (gen_rapid d hr) (smul_rapid hg _) hu,
    Compass.left_mul hg hu,mul_add,mul_smul_comm,
    Quartic.bracket_add hr hw (smul_rapid (hP.2 hf) _),
    Quartic.bracket_mul hr (hP.2 hf)]
  have eq₀ (u : Wave) : part 0 u = u := rfl
  simp only [cell,eq₀]
  linear_combination he

lemma comm_pure (hP : Multiplier P) (d : Letter)
    (hg : rapidWave g) (hf : rapidWave f) :
    comm d (cell P 0 0) g f = - cell (slope d P) 0 0 g f := by
  rw [comm_cell hP d _ _ hg hf]
  simp [defect]

lemma energy_step (hf : rapidWave f) (d : Letter) :
    waveNorm (gen d f) ^ 2 ≤ waveNorm f * waveNorm (gen d (gen d f)) := by
  rw [sq,← Trial.self_norm (gen_rapid d hf),
    eq_neg_of_add_eq_zero_left (skew d hf (gen_rapid d hf)),norm_neg]
  exact Quartic.norm_bound hf (gen_rapid d (gen_rapid d hf))


end Corner.Words
