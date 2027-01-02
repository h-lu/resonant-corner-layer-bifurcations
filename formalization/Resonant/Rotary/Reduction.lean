module
public import Resonant.Rotary.Choice
public import Resonant.Reference.Result

@[expose] public noncomputable section
namespace Corner.Rotary
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}
open Rotation (ray dir)
variable {g : E (k+1+j) ≃ₗᵢ[ℝ] E (k+1+j)}
    {U Y : Family (k+1+j)} {u u' : Field (k+1+j)}
    {A : Data n} {f l : Field n} {a₀ b₀ : E n} {F : Set (E (k+1+j))}

def Interior (v : Normal) (d : Data (k+1)) (j : ℕ) :=
  ∀ r, Geometry (rotated d j r) → ∀ D, Label d D → D.Nonempty →
    ∀ U, Reference v (rotated d j r) (quotient (k+1) j ⁻¹' D) U → Approx d j r U

def Index (v : Normal) (A : Data n) :=
  ∀ D, Label A D → D.Nonempty → ∀ U, Reference v A D U →
    ∀ Y, FlatChoice.Chosen A U Y → Weyl v A D Y

lemma index_of_comparison
    (H : ∀ D, Label A D → D.Nonempty → ∀ U, Reference v A D U →
      ∀ W, Expansion v A D U W → Comparison v A D U W) : Index v A := by
  intro D hD hn U hu Y hy
  obtain ⟨W,hW⟩ := hu.2.2.2.1
  exact hy.index (H _ hD hn _ hu W hW) hn

lemma of_quotient {K : ℝ} (hd : Geometry d) (hp : HalfSpace d)
    (hu : Rotation.solves d j h p)
    (hs : ∀ x ∈ (rotated d j r).closed, |p (quotient (k+1) j x) - U h x| ≤ h^K) :
    At d j r U h K :=
  ⟨p ∘ quotient (k+1) j,(Rotation.solves_iff hd hp _ _ _ _).mpr hu,hs,
    fun _ _ _ _ he => congrArg p he⟩

theorem lifted (hv : Calibrated v) (hd : Geometry d) (hp : HalfSpace d) (hj : 1 ≤ j)
    (hi : ∀ r, Geometry (rotated d j r) → Index v (rotated d j r))
    (he : Interior v d j) : Lifted v d j := by
  refine ⟨⟨_,Rotation.tubular hd hp j⟩,fun r ht => ?_⟩
  have ha := Rotation.geometry hd hp hj ht
  refine ⟨ha,referenceExists v hv _ ha,?_⟩
  intro F hF U hu
  rcases F.eq_empty_or_nonempty with h0|hn
  · subst F
    exact empty_select hv hd hp ha hu
  have hD := Rotation.image_label hp hj hF
  have hh := he r ha _ hD (hn.image _) U
  rw [Rotation.saturated hp hj hF] at hh
  obtain ⟨Y,hy,hf⟩ := diagonal ha (hh hu)
  exact ⟨Y,hy.select hv ha hF hu (fun _ => hi r ha F hF hn U hu Y hy),hf⟩

end Corner.Rotary
