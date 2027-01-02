module
public import Resonant.Zoom.Pull
public import Resonant.Smooth.Combine

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}



lemma lap_inf (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (Lap f) x := by
  refine (ContDiffAt.sum (s := Finset.univ)
    (f := fun j => D (D f (standard j)) (standard j))
    (fun j _ => D_inf (D_inf hf _) _)).congr_of_eventuallyEq ?_
  exact ((hf.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by decide)).mono fun _ hi => lap_d hi

lemma smoothN {A' : Family N} (hU : SmoothN d A') :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ClassicalField d (A' h) ∧ Smooth d.closed (A' h) := by
  filter_upwards [hU] with h hh
  have hm : Smooth d.closed (A' h) := fun x hx => (hh.2 x hx).comp (f := fun y => (h,y)) x
    (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨⟨fun x hx => (hm x hx).of_le (by simp),hh.1⟩,hm⟩

open Folds in
lemma smooth_solution (hd : Geometry d) (hs : Solves d s f) :
    ∃ g, Smooth d.closed g ∧ Same d f g := by
  let P : Base N := ⟨d,hd⟩
  let _ : CompactSpace (↥P.d.closed) := isCompact_iff_compactSpace.mp P.ok.compact
  have hz : Smooth P.d.closed (0 : Field N) := fun _ _ => contDiffAt_const
  let w := res P (Nonlinear.classical_cont hs.2.1)
  have h0 : P.d.perturb 0 = d := by simp [Data.perturb,P]
  have he : eqn (s^3) w (restricted P hz) = 0 :=
    to_eqn hz (by rw [h0]; exact hs) (fun _ => rfl)
  let I : Opens ℝ := ⊤
  have hu : ∀ n, Curve I P n (fun _ => w) := curve_equation hz (l := fun _ => s^3)
    contDiffOn_const (fun _ _ => pow_pos hs.1 _) contDiffOn_const (fun _ _ => he)
  obtain ⟨W,hW,h⟩ := represent_curve hu (show (0:ℝ) ∈ I from trivial)
  refine ⟨W 0,fun x hx => (h.self_of_nhds x hx).comp (f := fun y => (0,y)) x
    (contDiffAt_const.prodMk contDiffAt_id),fun x hx => (hW.self_of_nhds ⟨x,hx⟩).symm⟩

lemma interior_smooth (hd : Geometry d) (hs : Solves d s f) : Smooth d.Ω f := by
  obtain ⟨g,hg,he⟩ := smooth_solution hd hs
  exact fun x hx => (hg x (subset_closure hx)).congr_of_eventuallyEq
    ((hd.isOpen.eventually_mem hx).mono fun y hy => he (subset_closure hy))

lemma sample_diff (A : ι → Field N) (a : ι → E N) (h c : ι → ℝ) (v : E N) :
    diff (sample a h c A) v =
      sample a h (fun i => c i * h i) (diff A v) := by
  funext i x
  unfold diff sample D
  rw [fd_mul,fd_zoom,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
  rfl

lemma sample_lap {a' : E N} {r' : ℝ} (hf : ContDiffAt ℝ 2 f (a'+r' • x)) (c' : ℝ) :
    Lap (fun z => c' * zoom a' r' f z) x = c' * (r'^2 * Lap f (a'+r' • x)) := by
  have hz : ContDiffAt ℝ 2 (zoom a' r' f) x := hf.comp (f := fun z => a'+r' • z) x (by fun_prop)
  rw [lap_mul c' hz,lap_zoom _ _ _ _ hf]

end Corner.Zoom

