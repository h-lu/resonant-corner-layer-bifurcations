module
public import Resonant.Rotation.Metric
public import Resonant.Shell.Radial

@[expose] public noncomputable section
namespace Corner.Rotation
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}

def heightL (k : ℕ) : E (k+1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last k)

lemma heightL_apply (a : E (k+1)) : heightL k a = tau a := (last_coord a).symm

lemma tau_smooth (k : ℕ) : ContDiff ℝ ∞ (tau (N := k+1)) := by
  rw [show tau (N := k+1) = heightL k from (funext heightL_apply).symm]
  exact (heightL k).contDiff

lemma joint (k j : ℕ) :
    ContDiff ℝ ∞ (fun z : E (j+1) × E (k+1) => ray z.1 z.2) := by
  have ha := (small k).fst.contDiff.comp
    (contDiff_snd (E := E (j+1)) (F := E (k+1)) (𝕜 := ℝ) (n := ∞))
  exact (big k j).split.symm.contDiff.comp
    (ha.prodMk (((tau_smooth k).comp contDiff_snd).smul contDiff_fst))

lemma snd_ne (hx : 0 < tau (quotient (k+1) j x)) : (big k j).snd x ≠ 0 := by
  rw [height] at hx
  exact norm_pos_iff.mp hx

lemma direction_smooth (hx : 0 < tau (quotient (k+1) j x)) :
    ContDiffAt ℝ ∞ (dir (k := k) (j := j)) x := by
  have hu : ContDiffAt ℝ ∞ (big k j).snd x := (big k j).snd.contDiff.contDiffAt
  exact ((hu.norm ℝ (snd_ne hx)).inv (norm_ne_zero_iff.mpr (snd_ne hx))).smul hu

lemma smooth (hx : 0 < tau (quotient (k+1) j x)) :
    ContDiffAt ℝ ∞ (quotient (k+1) j) x := by
  have hf : ContDiffAt ℝ ∞ (big k j).fst x := (big k j).fst.contDiff.contDiffAt
  have hg : ContDiffAt ℝ ∞ (big k j).snd x := (big k j).snd.contDiff.contDiffAt
  have hs := (hg.norm ℝ (snd_ne hx)).smul (contDiffAt_const (c := !₂[(1:ℝ)]))
  have he : quotient (k+1) j = fun y =>
      (small k).split.symm ((big k j).fst y, ‖(big k j).snd y‖ • !₂[(1:ℝ)]) := by
    funext y
    rw [view,pack,Axes.join]
    congr 2
    ext i
    fin_cases i
    simp
  rw [he]
  exact (small k).split.symm.contDiff.contDiffAt.comp x (hf.prodMk hs)

end Corner.Rotation
