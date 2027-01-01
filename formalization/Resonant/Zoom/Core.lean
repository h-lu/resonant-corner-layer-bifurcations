module
public import Resonant.Zoom.Tail
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



def root (d : Data N) (x : E N) := (d.κ x)^(1/3:ℝ)

def core (v : Normal) (d : Data N) (D' : Set (E N)) (s : ℝ) :=
  fun x => W₀ v d D' x s - d.κ x * |s|

lemma kappa_around (hd : Geometry d) (hy : y ∈ d.surface) :
    ∀ᶠ z in 𝓝 y, 0 < d.κ z ∧ ContDiffAt ℝ ∞ (root d) z := by
  have hp := hd.positive _ hy
  have ht := (smooth_grad (k := ∞) ((hd.gap_smooth y hy.1).of_le (by simp))).continuousAt.norm
  filter_upwards [hd.isOpen.eventually_mem (hd.2.2.2.2.2.2.1 hy),ht.eventually
    (Ioi_mem_nhds hp)] with z hz he
  have hp : 0 < d.κ z := he
  have hg := smooth_grad (k := ∞) ((hd.gap_smooth z (subset_closure hz)).of_le (by simp))
  have hk : ContDiffAt ℝ ∞ d.κ z := hg.norm ℝ (norm_pos_iff.mp hp)
  exact ⟨hp,hk.rpow_const_of_ne hp.ne'⟩

lemma core_eq (hd : Geometry d) (hy : y ∈ d.surface) (hD : Label d D') (v : Normal) :
    ∀ᶠ z in 𝓝 y, ∀ s, core v d D' s z =
      root d z * (root d z * remainder (if y ∈ D' then v.lower else v.upper) s (root d z)) := by
  filter_upwards [W_choice (v := v) hd hD hy,kappa_around hd hy] with z hz hk s
  obtain ⟨_,h₂,h₃⟩ := root_laws hk.1
  rw [core,hz,← h₂]
  unfold root remainder
  rw [mul_comm s]
  linear_combination |s| * h₃

lemma core_reg (hd : Geometry d) (hv : Calibrated v) (hD : Label d D') (hy : y ∈ d.surface)
    (s : ℝ) : Around y (core v d D' s) := by
  have hw : ContDiff ℝ ∞ (if y ∈ D' then v.lower else v.upper) := by
    split
    · exact hv.lower.smooth
    · exact hv.upper.smooth
  filter_upwards [(core_eq hd hy hD v).eventually_nhds,kappa_around hd hy] with z he hk
  have hr := hk.2
  have hs : ContDiffAt ℝ ∞ (fun x => remainder (if y ∈ D' then v.lower else v.upper) s
      (root d x)) z :=
    (hw.contDiffAt.comp (f := fun x => s*root d x) z (contDiffAt_const.mul hr)).sub
      (contDiffAt_const.mul hr)
  exact (hr.mul (hr.mul hs)).congr_of_eventuallyEq (he.mono fun _ h => h s)

lemma core_germ (hd : Geometry d) (hv : Calibrated v) (hD : Label d D')
    (ha : Tendsto a U (𝓝 y)) (hy : y ∈ d.surface) (c : ι → ℝ) :
    ∃ f, ∀ n, Germ U a y n (fun i => core v d D' (c i)) f := by
  let V : Line := if y ∈ D' then v.lower else v.upper
  have hm : Matched V := by
    dsimp only [V]
    split
    · exact hv.lower
    · exact hv.upper
  have ht := kappa_around hd hy
  have hr := ht.self_of_nhds.2
  have hp : 0 < root d y := Real.rpow_pos_of_pos (hd.positive _ hy) _
  have hV := hv.laws.2.2.2.1 V hm
  obtain ⟨W,hW⟩ := limit_remainder hV.1 hV.2.2.2 c (hr.continuousAt.tendsto.comp ha) hp
  refine ⟨fun x => root d x*(root d x*W (root d x)),fun n => ?_⟩
  have H := Germ.fixed (n := n) ha (ha.eventually (ht.mono fun _ h => h.2)) hr
  have h := H.smul (H.smul (H.follow (hW n)))
  apply h.congr _ (Eventually.of_forall fun _ => rfl)
  filter_upwards [ha.eventually (core_eq hd hy hD v).eventually_nhds] with i he
  exact he.mono fun _ h => (h (c i)).symm


end Corner.Zoom

