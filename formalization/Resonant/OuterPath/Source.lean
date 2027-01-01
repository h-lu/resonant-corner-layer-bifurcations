module
public import Resonant.OuterPath.Solve

@[expose] public noncomputable section
namespace Corner.OuterPath
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {W H : Profile N} {V : Line}
variable {M : Setup N} {b : ι → Spot M.P}


abbrev Sequence (N : ℕ) := ℕ → Profile N
def fiber (L : Sequence N) (a : Site N) : Coeff N := fun j => L j a

def rhs (M : Setup N) (L : Sequence N) (j : ℕ) : Profile N :=
  fun a => forcing (distance M a) (err M a) (base a) (fiber L a) j

def slope (M : Setup N) (W : Profile N) : Slow N ℝ :=
  fun a => nextFlux (mass a) (distance M a) (W a)

variable {L L' : Sequence N}

lemma rhs_congr (M : Setup N) (he : ∀ i < j+1, L i = L' i) : rhs M L j = rhs M L' j :=
  funext fun a => forcing_congr fun i hi => congrFun (he i hi) a

namespace Waves

lemma slow (h : Waves M W) : Waves M (fun a => RefBuild.slow (W a)) :=
  total (I := Finset.univ)
    (F := fun i a => pd (pd (W a) (RefBuild.axis i)) (RefBuild.axis i)) fun i _ =>
      (h.dir (RefBuild.axis i)).dir (RefBuild.axis i)

lemma mixed (h : Waves M W) : Waves M (fun a => RefBuild.mixed (distance M a) (W a)) := by
  refine total (I := Finset.univ) (F := fun i a =>
    coeff (df (df (distance M a) (RefBuild.axis i)) (RefBuild.axis i)) * rd (W a) 1 +
    coeff (fun x => 2 * df (distance M a) (RefBuild.axis i) x) * pd (rd (W a) 1) (RefBuild.axis i)) ?_
  intro i _
  have hc := (phase_stable M).dir (RefBuild.axis i)
  exact ((fixed (hc.dir (RefBuild.axis i))).mul (h.line 1)).add
    ((fixed ((Stable.const M (2:ℝ)).mul hc)).mul ((h.line 1).dir (RefBuild.axis i)))

lemma drift (h : Waves M W) :
    Waves M (fun a => RefBuild.drift (distance M a) (err M a) (W a)) :=
  h.mixed.add ((fixed (err_stable M)).mul h.tsecond)

lemma flux (h : Waves M W) : Stable M (OuterPath.slope M W) :=
  (h.at_line 0).flux

end Waves

lemma source (h : ∀ i < j+1, Waves M (L i)) : Waves M (rhs M L j) := by
  have ht : Waves M (fun a => quadratic (fiber L a) j) :=
    Waves.total (I := Finset.range (j+1)) (F := fun i => L i * L (j-i)) fun i hi =>
      (h _ (Finset.mem_range.mp hi)).mul (h _ (by omega))
  have he : Waves M (fun a => if j = 0 then coeff (Lap (base a)) else
      RefBuild.slow (fiber L a (j-1))) := by
    by_cases hj : j = 0
    · simp only [ite_eq_left hj]
      exact Waves.fixed (base_stable M).lap
    simp only [ite_eq_right hj]
    exact (h (j-1) (by omega)).slow
  exact ((h j (by omega)).drift.add he).sub ht


end Corner.OuterPath
