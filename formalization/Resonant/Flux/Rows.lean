module
public import Resonant.Flux.Central

@[expose] public noncomputable section
namespace Corner.Flux
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}


def part (h : ℝ) (u : Wave) (i : Axis) (z x : ℝ) :=
  (FlatForm.wt h i:ℂ) * atSlot (waveJet u) i z x

def rowWave (S : Scale) (M : Cylinder) (h : ℝ) (u : Wave) (i : Axis) : Wave :=
  fun z x => ∑ j, (Shear.normalized S M i j h (z,x):ℂ) * part h u j z x

def rowVector (M : Cylinder) (h : ℝ) (r : graph S.A) (i : Axis) : H :=
  ∑ j, (FlatForm.wt h i:ℂ)⁻¹ • mult (Strip.correction S M h i j) (slot S j r)

lemma row_rep (hd : Valid M h) (hu : rapidWave u) (i : Axis) :
    Rep (rowVector M h (Meridian.lift S hu) i) (rowWave S M h u i) := by
  let F : Axis → Wave := fun j z x =>
    (Shear.normalized S M i j h (z,x):ℂ) * part h u j z x
  have he : rowWave S M h u i = ∑ j, F j := by
    funext z x
    simp only [rowWave,Finset.sum_apply,F]
  rw [he,rowVector]
  apply Rep.sum
  intro j _
  have hp : (FlatForm.wt h i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Shear.wt_pos hd.hp i).ne'
  have hi := ((hd.corrected S i j).good.rep (slot_rep (lifted S hu) j)).smul (FlatForm.wt h i:ℂ)⁻¹
  have hx : (FlatForm.wt h i:ℂ)⁻¹ •
      (asWave (Strip.correction S M h i j) * atSlot (waveJet u) j) = F j := by
    funext z x
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,asWave,F,part,Shear.unscale S M i j hd.hp,
      Complex.ofReal_mul]
    field_simp
  rwa [hx] at hi

def evaluate (h : ℝ) (s : graph S.A) (Y : Axis → H) :=
  ∑ i, (FlatForm.wt h i:ℂ) * ⟪slot S i s,Y i⟫_ℂ

lemma row_pair (s r : graph S.A) (M : Cylinder) (hh : 0 < h) :
    ⟪s,patch S M h r⟫_ℂ = evaluate h s (rowVector M h r) := by
  simp only [patch,sum_apply,inner_sum,entry_pair,evaluate,rowVector,inner_smul_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hp : (FlatForm.wt h i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Shear.wt_pos hh i).ne'
  rw [mul_inv_cancel_left₀ hp]


end Corner.Flux
