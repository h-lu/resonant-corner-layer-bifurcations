module
public import Resonant.Doublet.Proximity

@[expose] public noncomputable section
namespace Corner.Doublet
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}

open Duo
variable {b₁ b₂ : ℝ} {u₁ u₂ : graph S.A} {X : ℂ × ℂ}
variable {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {U V : ℝ → Line}
variable {p₁ : Ripple.Window v M} {i₀ j₀ : Axis}


def jet (S : Scale) (h : ℝ) (i : Axis) : graph S.A →L[ℂ] H :=
  (FlatForm.wt h i:ℂ) • slot S i

lemma jet_rep (S : Scale) (h : ℝ) (i : Axis) (hf : rapidWave f) :
    Rep (jet S h i (Meridian.lift S hf)) (Flux.part h f i) :=
  (slot_rep (lifted S hf) i).smul _

lemma jet_bound (hm : ModelSmooth M) (hh : 0 ≤ h) (u : graph S.A) (i : Axis) :
    ‖jet S h i u‖ ≤ constant M * Real.sqrt (Rungs.weight M h u) := by
  rw [jet,smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (FlatForm.wt_nonneg hh _)]
  exact Rungs.slot_size hm h u i

lemma part_star (hf : rapidWave f) (i : Axis) (h : ℝ) :
    Flux.part h (star f) i = star (Flux.part h f i) := by
  funext z x
  simp only [Flux.part,Flux.slot_star hf,Pi.star_apply,Complex.star_def,map_mul,Complex.conj_ofReal]

def blend (X : ℂ × ℂ) (f : Wave) := X.1 • f + X.2 • star f

lemma jet_mix (S : Scale) (h : ℝ) (i : Axis) (hf : rapidWave f) (X : ℂ × ℂ) :
    Rep (jet S h i (mix (Meridian.lift S hf) (Meridian.lift S (star_rapid hf)) X))
      (blend X (Flux.part h f i)) := by
  have ht := jet_rep S h i (star_rapid hf)
  rw [part_star hf] at ht
  rw [mix,map_add,map_smul,map_smul]
  exact ((jet_rep S h i hf).smul _).add (ht.smul _)

lemma blend_sub (X : ℂ × ℂ) (f g : Wave) : blend X f - blend X g = blend X (f-g) := by
  rw [blend,blend,blend,star_sub,smul_sub,smul_sub]
  abel

lemma blend_ok (hf : rapidWave f) (X : ℂ × ℂ) : rapidWave (blend X f) :=
  add_rapid (smul_rapid hf _) (smul_rapid (star_rapid hf) _)

lemma blend_le (hX : ‖X‖ ≤ 4) (f : Wave) (z x : ℝ) :
    ‖blend X f z x‖ ≤ 8 * ‖f z x‖ := by
  simp only [blend,Pi.add_apply,Pi.smul_apply,Pi.star_apply,smul_eq_mul]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_star,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hX,norm_fst_le X,norm_snd_le X]) (norm_nonneg _)

lemma blend_bound (hX : ‖X‖ ≤ 4) (hf : Flux.Major f c) : Flux.Major (blend X f) (8*c) := by
  intro z x
  refine (mul_le_mul_of_nonneg_left (blend_le hX f z x) (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf z x) (by norm_num)


end Corner.Doublet
