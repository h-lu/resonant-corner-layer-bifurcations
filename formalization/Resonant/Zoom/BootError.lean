module
public import Resonant.Zoom.Peak
public import Resonant.Zoom.BootReference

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

def error (R : Family N) (A : ι → Field N) (h : ι → ℝ) := fun i => A i - R (h i)

lemma error_lap {i : ι} (hd : Geometry d) (ht : r i = t i * h i)
    (ha : Solves d (h i) (A i)) (hr : ClassicalField d (R (h i)))
    (hx : a i + r i • x ∈ d.Ω) :
    Lap (sample a r c (error R A h) i) x =
      t i * (scaled d a h r t A i x + scaled d a h r t (R ∘ h) i x) *
        sample a r c (error R A h) i x +
        c i*h i*t i^2 * residual d R (h i) (a i+r i • x) := by
  have hl := split_eq hd ha hr (subset_closure hx)
  have hh := ha.1
  unfold scaled sample error
  rw [sample_lap ((Nonlinear.sub_classical ha.2.1 hr).1 _ (subset_closure hx))]
  simp only [zoom,Function.comp_apply,ht] at hl ⊢
  simp only [Pi.sub_apply]
  simp only [Pi.sub_apply] at hl
  field_simp
  linear_combination c i * t i ^ 2 * hl

lemma Ratio.error_jets (H : Ratio l d a h r t) (hR : Reference v d D' R)
    (hs : ∀ᶠ i in l, Solves d (h i) (A i))
    (hc : ∀ᶠ i in l, c i ≠ 0) (hl : Limited l (fun i => t i / h i / c i))
    (he : SmallJets l d (fun i => c i*h i*t i^2) (residual d R ∘ h))
    (hb : Bdd l (sample a r c (error R A h))) :
    BoundedJets l (sample a r c (error R A h)) := by
  have hS := H.parameter.eventually (smoothN hR.1)
  have ha : Local l (sample a r c (error R A h)) := H.toWindow.local_reg _ (by
    filter_upwards [hs,hS] with i hi hr x hx
    exact (interior_smooth H.geom hi x hx).sub (hr.2 x (subset_closure hx)))
  have hT : BoundedJets l (fun i (_ : E N) => t i) := .const H.small_t
  have hL : BoundedJets l (fun i (_ : E N) => t i / h i / c i) := .const hl
  have hJ := H.ref_jets hR
  have hW := hJ.add hJ
  have hr := he.sample_jets H.toWindow
  apply boot ha hb
  intro n ih
  have h1 := (hW.2 n).add ((hL.2 n).mul ih hL.1 ha) hW.1 (hL.1.mul ha)
  have h2 := hW.1.add (hL.1.mul ha)
  have h3 := (hT.2 n).mul h1 hT.1 h2
  have h4 := hT.1.mul h2
  refine ((h3.mul ih h4 ha).add (hr.2 n) (h4.mul ha) hr.1).congr ?_
  intro L
  filter_upwards [H.inside L,H.size,hs,hS,hc] with i hi ht hu hv hc x hx
  unfold delta
  rw [error_lap H.geom ht.1 hu hv.1 (hi x hx)]
  simp only [Pi.mul_apply,Pi.add_apply,scaled,sample,error,zoom,Function.comp_apply,Pi.sub_apply]
  rw [← mul_assoc (t i / h i / c i),div_mul_cancel₀ _ hc]
  ring


end Corner.Zoom

