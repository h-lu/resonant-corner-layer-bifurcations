module
public import Resonant.Zoom.Ratio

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



variable {t : ι → ℝ}

lemma scaled_lap {i : ι} (hd : Geometry d) (hh : 0 < h i) (ht : r i = t i * h i)
    (hf : ClassicalField d (R (h i))) (hx : a i + r i • x ∈ d.Ω) :
    Lap (scaled d a h r t (R ∘ h) i) x =
      t i * (scaled d a h r t (R ∘ h) i x * scaled d a h r t (R ∘ h) i x -
        (sample a r (fun j => t j/h j) (fun _ => d.q) i x) *
        (sample a r (fun j => t j/h j) (fun _ => d.q) i x)) -
        t i^3*h i * Lap d.p (a i+r i • x) -
        t i^3*residual d R (h i) (a i+r i • x) := by
  have hp := (hd.mean_smooth _ (subset_closure hx)).of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  have hu := hf.1 _ (subset_closure hx)
  simp only [scaled,sample,Function.comp_apply]
  unfold sample
  rw [sample_lap (f := R (h i)-d.p) (hu.sub hp),
    show Lap (R (h i)-d.p) (a i+r i • x) = _ from hu.laplacian_sub hp]
  simp only [zoom,Pi.sub_apply,residual,F,ht,Lap]
  field_simp
  ring

lemma Ratio.ref_jets (H : Ratio l d a h r t) (hR : Reference v d D' R) :
    BoundedJets l (scaled d a h r t (R ∘ h)) := by
  have hd := H.geom
  have hS := H.parameter.eventually (smoothN hR.1)
  have ht : Local l (scaled d a h r t (R ∘ h)) := H.toWindow.local_reg _
    (hS.mono fun i hi x hx => (hi.2 x (subset_closure hx)).sub (hd.mean_smooth _ (subset_closure hx)))
  have hg := H.gap_jets
  have hj : BoundedJets l (fun i (_ : E N) => t i) := .const H.small_t
  have hL : Limited l (fun i => t i ^ 3) := by
    refine ⟨1,H.size.mono fun i hi => ?_⟩
    rw [abs_of_pos (pow_pos hi.2.1 3)]
    exact pow_le_one₀ hi.2.1.le hi.2.2
  have hp := H.toWindow.fixed (hL.mul (limited (H.parameter.mono_right nhdsWithin_le_nhds)))
    (f := Lap d.p) (fun x hx => lap_inf (hd.mean_smooth x hx))
  have hr := H.residual_jets hR.2.1
  apply boot ht (H.scaled_bdd hR.2.2.1)
  intro n ih
  have h1 := (ih.mul ih ht ht).sub ((hg.mul hg).2 n) (ht.mul ht) (hg.mul hg).1
  have h2 := (ht.mul ht).sub (hg.mul hg).1
  refine ((((hj.2 n).mul h1 hj.1 h2).sub (hp.2 n) (hj.1.mul h2) hp.1).sub
    (hr.2 n) ((hj.1.mul h2).sub hp.1) hr.1).congr ?_
  intro L
  filter_upwards [H.inside L,H.hp,H.size,hS] with i hi hh hi' hs x hx
  exact (scaled_lap (R := R) hd hh hi'.1 hs.1 (hi x hx)).symm

lemma View.ref_jets (V : View l d a h y) (hd : Geometry d) (hR : Reference v d D' R) :
    BoundedJets l (state d a h (R ∘ h)) := by
  simpa only [scaled,state,one_div] using (V.ratio hd).ref_jets hR


end Corner.Zoom

