module
public import Resonant.Gauge.Coefficients

@[expose] public noncomputable section
namespace Corner.OuterPath
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {W H : Profile N} {V : Line}


structure Setup (N : ℕ) where
  P : Pool N
  cut : Plan
  fits : ∀ d ∈ P.S, Fits cut d

namespace Setup

lemma choose (P : Pool N) : ∃ M : Setup N, M.P = P := by
  obtain ⟨cut,h⟩ := plan P.compact
  exact ⟨⟨P,cut,h⟩,rfl⟩

variable (M : Setup N)
abbrev r := M.cut.r
abbrev η := M.cut.η
abbrev χ := M.cut.χ
abbrev χb := M.cut.χb
lemma pos : 0 < M.r := M.cut.pos
lemma gap : 2*M.r < 8*M.r := by linarith [M.pos]
lemma wall : ∀ d ∈ M.P.S, Wall d (8*M.r) := fun d hd => (M.fits d hd).wall
def distant (d : Data N) := {x ∈ d.closed | M.r ≤ surfDist d x}
lemma off (d : Data N) : M.distant d ⊆ RefBuild.off d :=
  fun _ hx => past_off hx.1 (M.pos.trans_le hx.2)
lemma wall_distant (hd : d ∈ M.P.S) (hx : x ∈ frontier d.Ω) : x ∈ M.distant d := by
  have hr : bdryDist d x = 0 := infDist_zero_of_mem hx
  have hh := (M.fits d hd).gap x
  have := (M.P.compact.1 _ hd).tube.1
  exact ⟨frontier_subset_closure hx,by unfold r; linarith [M.cut.pos]⟩

lemma lower_gap : ∃ c > 0, ∀ d ∈ M.P.S, ∀ x ∈ M.distant d, c ≤ |d.q x| := by
  obtain ⟨c,hc,h⟩ := Mobile.away M.P.compact M.pos
  exact ⟨c,hc,fun d hd x hx => (lt_of_not_ge fun ht => hx.2.not_gt (h d hd x hx.1 ht)).le⟩

lemma lower_rate : ∃ c > 0, ∀ d ∈ M.P.S, ∀ x ∈ M.distant d, c ≤ rate d x := by
  obtain ⟨c,hc,h⟩ := M.lower_gap
  exact ⟨Real.sqrt (2*c),by positivity,fun d hd x hx =>
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h d hd x hx) two_pos.le)⟩

lemma phase (hd : d ∈ M.P.S) : Phase d (rate d) (RefBuild.phase d M.η) (defect d M.η) :=
  (M.fits d hd).phase_ok (M.P.compact.1 _ hd)

end Setup


end Corner.OuterPath
