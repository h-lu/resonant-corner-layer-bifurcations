module
public import Resonant.GraphBounds.Modes

@[expose] public noncomputable section
namespace Corner.ModelTail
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
variable {δ : ℝ}


def up (n : ℕ) (f : Wave) : Wave := fun z x => (z:ℂ)^n * f z x

lemma up_rapid (n : ℕ) (hf : rapidWave f) : rapidWave (up n f) := by
  induction n with
  | zero => rwa [show up 0 f = f by funext z x; simp [up]]
  | succ n ih =>
    rw [show up (n+1) f = along id * up n f by
      funext z x; simp [up,along,pow_succ',mul_assoc]]
    exact Words.coord.product ih

lemma up_comm (m n : ℕ) (f : Wave) : up n (up m f) = up m (up n f) := by
  funext z x
  exact mul_left_comm _ _ _

lemma slide (n : ℕ) (f g : Wave) : bracket (up n g) f = bracket g (up n f) := by
  unfold bracket
  congr 1
  funext z x
  simp only [up,star_mul,Complex.star_def,map_pow,Complex.conj_ofReal]
  ring

lemma up_mul (n : ℕ) (f g : Wave) : up n (f*g) = f * up n g := by
  funext z x
  exact mul_left_comm _ _ _

def rate (n : ℕ) (i : Axis) : ℂ := if i = 1 then ((n:ℂ)+1) else 0

lemma part_up (n : ℕ) (i : Axis) (hf : rapidWave f) :
    part i (up (n+1) f) = up (n+1) (part i f) + rate n i • up n f := by
  fin_cases i
  · simp [rate,part,atSlot,waveJet]
  · change dz (up (n+1) f) = up (n+1) (dz f) + ((n:ℂ)+1) • up n f
    funext z x
    have hd := (((hasDerivAt_id' z).ofReal_comp.pow (n+1)).mul (has_dz hf z x)).deriv
    change dz (up (n+1) f) z x = _ at hd
    simpa only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Complex.ofReal_one,mul_one,one_mul,Pi.pow_apply,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,up,add_comm,mul_assoc] using hd
  · simp only [rate,show (⟨2,by decide⟩ : Axis) ≠ 1 by decide,ite_false,zero_smul,add_zero]
    change dx (up (n+1) f) = up (n+1) (dx f)
    funext z x
    exact ((has_dx hf z x).const_mul ((z:ℂ)^(n+1))).deriv

lemma first (hP : Words.Multiplier P) (n : ℕ) (I J : Axis)
    (hg : rapidWave g) (hf : rapidWave f) :
    cell P I J (up (n+1) g) f - cell P I J g (up (n+1) f) =
      rate n I * cell P 0 J (up n g) f - rate n J * cell P I 0 g (up n f) := by
  have hi := part_rapid I hg
  have hj := part_rapid J hf
  have hc : conj (rate n I) = rate n I := by unfold rate; split <;> simp
  rw [cell,cell,part_up n I hg,part_up n J hf,
    Compass.left_add (up_rapid _ hi) (smul_rapid (up_rapid n hg) _) (hP.2 hj),
    Compass.left_mul (up_rapid n hg) (hP.2 hj),hc,slide,up_mul,
    mul_add,mul_smul_comm,Quartic.bracket_add hi (hP.2 (up_rapid _ hj))
      (smul_rapid (hP.2 (up_rapid n hf)) _),Quartic.bracket_mul hi (hP.2 (up_rapid n hf))]
  rw [add_sub_add_left_eq_sub]
  rfl

end Corner.ModelTail
