module
public import Resonant.Zoom.InnerScale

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



def bend (d : Data N) (y : E N) (s : ℝ) :=
  fun x => s⁻¹ • (d.normal (y+s • x)-d.normal y)

lemma bend_deriv (d : Data N) (y : E N) (hs : 0 < s) (x : E N) :
    fderiv ℝ (bend d y s) x = fderiv ℝ d.normal (y+s • x) := by
  change fderiv ℝ (s⁻¹ • (fun z => d.normal (y+s • z)-d.normal y)) x = _
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_sub_const,
    fderiv_comp_smul (f := fun z => d.normal (y+z)),fderiv_comp_add_left,
    inv_smul_smul₀ hs.ne']

lemma View.bend_germ (V : View l d a h y) (hd : Geometry d) (k : ℕ) :
    Germ l (fun _ => 0) 0 k (fun i => bend d (a i) (h i)) (fderiv ℝ d.normal y) := by
  have hr : ∀ᶠ i in l, ContDiffAt ℝ ∞ (bend d (a i) (h i)) 0 := by
    filter_upwards [V.center] with i hi
    have ht : ContDiffAt ℝ ∞ d.normal (a i+h i • (0:E N)) := by
      simpa using normal_inf hd hi
    exact (contDiffAt_const (c := (h i)⁻¹)).smul ((ht.comp (f := fun x => a i+h i • x) 0
      (by fun_prop)).sub contDiffAt_const)
  have hv : Tendsto (fun i => bend d (a i) (h i) 0) l (𝓝 (fderiv ℝ d.normal y 0)) := by
    simp [bend]; exact tendsto_const_nhds
  refine ⟨hr,ContinuousLinearMap.contDiff _ |>.contDiffAt,?_⟩
  cases k with
  | zero => exact hv
  | succ k =>
    refine ⟨hv,?_⟩
    have ht := germ_zoom V.tend V.zero (tendsto_const_nhds (x := (0:E N))) k
    have hh := ht.follow (Germ.fixed (m₀ := fderiv ℝ d.normal) ht.val
      (V.center.mono fun i hi => (normal_inf hd (by simpa)).fderiv_right (by simp))
      ((normal_inf hd (by simpa using V.base)).fderiv_right (by simp)))
    refine (hh.congr (g := fun i => fderiv ℝ (bend d (a i) (h i)))
      (g₀ := fderiv ℝ (fderiv ℝ d.normal y)) ?_ ?_).jets
    · exact V.pos.mono fun i hi => Eventually.of_forall fun x => (bend_deriv d (a i) hi x).symm
    · exact Eventually.of_forall fun x => by simp

def offset (d : Data N) (y : E N) (s t : ℝ) := fun x => x + t • bend d y s x

lemma offset_rep (d : Data N) (y : E N) (hs : 0 < s) (t : ℝ) (x : E N) :
    d.atR (y+s • x) t = d.atR y t + s • offset d y s t x := by
  unfold Data.atR offset bend
  rw [smul_add,smul_comm s t,smul_inv_smul₀ hs.ne',smul_sub]
  abel

lemma View.offset_jet (V : View U d a h y) (hd : Geometry d) (hr : Tendsto r U (𝓝 s))
    (hA : BoundedJets U (sample (fun i => d.atR (a i) (r i)) h c A)) :
    ∃ f, ∀ k, Germ U (fun _ => 0) 0 k (fun i z => c i * A i (d.atR (a i+h i • z) (r i))) f := by
  let p := fun i => d.atR (a i) (r i)
  let g := limF U (sample p h c A)
  let q := fun x => x + s • fderiv ℝ d.normal y x
  have hh (k) : Germ U (fun _ => 0) 0 k (fun i => offset d (a i) (h i) (r i)) q :=
    (Germ.id tendsto_const_nhds).add ((Germ.const hr).smul (V.bend_germ hd k))
  refine ⟨fun z => g (q z),fun k => ((hh k).follow (hA.germ (hh k).val k)).congr ?_
    EventuallyEq.rfl⟩
  filter_upwards [V.pos] with i hi
  exact Eventually.of_forall fun z => by dsimp only; rw [offset_rep d _ hi]; rfl


end Corner.Zoom

