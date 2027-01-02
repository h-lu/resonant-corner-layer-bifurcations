module
public import Resonant.Words.Generator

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


def dir : Letter → Plane
  | .vertical => (1,0)
  | .angle => (0,1)
  | .phase => 0

def slope (d : Letter) (P : Strip.Field) : Strip.Field :=
  fun p => fderiv ℝ P p (dir d)

def Multiplier (P : Strip.Field) := ContDiff ℝ ∞ P ∧
  ∀ ⦃f : Wave⦄, rapidWave f → rapidWave (asWave P * f)

lemma one : Multiplier 1 := by
  refine ⟨contDiff_const,fun f hf => ?_⟩
  rwa [show asWave (1 : Strip.Field) = 1 by funext z x; simp [asWave],one_mul]

lemma simple (hP : Slab h P) : Multiplier P := ⟨hP.smooth,fun _ hf => mul_rapid hP.rapid hf⟩

lemma confining (S : Scale) : Multiplier (fun p => S.L.potential p.1) :=
  ⟨S.L.valid.smooth.comp contDiff_fst,fun _ hf => (wall S).product hf⟩

lemma leibniz (hP : ContDiff ℝ ∞ P) (d : Letter) (hf : rapidWave f) :
    gen d (asWave P * f) = asWave (slope d P) * f + asWave P * gen d f := by
  funext z x
  have hp := (hP.differentiable (by simp) (z,x)).hasFDerivAt
  cases d with
  | vertical =>
    have he := hp.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z x))
    exact (he.ofReal_comp.mul (has_dz hf z x)).deriv
  | angle =>
    have he := hp.comp_hasDerivAt x ((hasDerivAt_const x z).prodMk (hasDerivAt_id' x))
    exact (he.ofReal_comp.mul (has_dx hf z x)).deriv
  | phase =>
    simp only [gen,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply,asWave,slope,dir,
      map_zero,Complex.ofReal_zero]
    ring

lemma Multiplier.slope' (hP : Multiplier P) (d : Letter) : Multiplier (slope d P) := by
  refine ⟨(hP.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,fun f hf => ?_⟩
  have hs := sub_rapid (gen_rapid d (hP.2 hf)) (hP.2 (gen_rapid d hf))
  rwa [leibniz hP.1 d hf,add_sub_cancel_right] at hs

def part (I : Axis) (f : Wave) := atSlot (waveJet f) I

lemma part_rapid (I : Axis) (hf : rapidWave f) : rapidWave (part I f) := by
  fin_cases I
  · exact hf
  · exact dz_rapid hf
  · exact dx_rapid hf

def defect (d : Letter) (I : Axis) : ℂ :=
  if d = .phase ∧ I = 1 then Complex.I else 0

lemma vertical_phase (hf : rapidWave f) : dz (gen .phase f) =
    gen .phase (dz f) + Complex.I • f := by
  rw [gen,Ripple.smul_z (coord.product hf)]
  funext z x
  have he : dz (along id*f) z x = 1 * f z x + (z:ℂ) * dz f z x :=
    ((hasDerivAt_id' z).ofReal_comp.mul (has_dz hf z x)).deriv
  simp only [Pi.smul_apply,smul_eq_mul,he,gen,Pi.add_apply,Pi.mul_apply,along,id_eq]
  ring

lemma angle_phase (hf : rapidWave f) : dx (gen .phase f) = gen .phase (dx f) := by
  rw [gen,Ripple.smul_x (coord.product hf)]
  exact congrArg (Complex.I • ·) (funext fun z => funext fun x =>
    ((has_dx hf z x).const_mul (z:ℂ)).deriv)

lemma part_gen (hf : rapidWave f) (d : Letter) (I : Axis) :
    part I (gen d f) = gen d (part I f) + defect d I • f := by
  cases d <;> fin_cases I <;> simp [defect,part,atSlot,waveJet]
  · rfl
  · exact (mixed hf).symm
  · exact mixed hf
  · rfl
  · exact vertical_phase hf
  · exact angle_phase hf


end Corner.Words
