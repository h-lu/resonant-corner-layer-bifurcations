module
public import Resonant.ChartMeasure.Mass

@[expose] public noncomputable section
namespace Corner.ChartMeasure
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}
open Mixed Away
variable {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  {F : E N → Z₀} {f : ι → E N → Z₀} {b₀ : Bool}
open ChartDomain
variable {δ₂ : Data 2} {δ₃ : Data 3} {Y₂ : ℝ → ℝ → E 2} {Y₃ : ℝ → ℝ → E 3}
  {β₂ : Field 2} {β₃ : Field 3} {L₂ : Slot → E 2} {L₃ : Slot → E 3}
  {s₂ : E 2} {s₃ : E 3} {G : Field N}
variable {u₁ u₂ : Field N} {V₁ V₂ : Fin l → Slot → ℝ} {F₁ F₂ : Slot → ℝ}


def square (𝓜 : Fin l → Cylinder) (h : ℝ) (V : Fin l → Slot → ℝ) (j : Fin l) (p : Slot) :=
  multiplier (𝓜 j) h p.1 p.2.1 * (V j p)^2

lemma mult_core (hm : ModelSmooth M) (hd : Strip.Valid M h) (hp : |p.1| < Rlog h) :
    multiplier M h p.1 p.2.1 =
      M.b (CylinderOp.scalePoint M h p).1 p.2.1 ^ 2 /
      M.U (CylinderOp.scalePoint M h p).1 p.2.1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := hm
  have hs : switch M h p.1 = 1 := by
    apply (he _).2.2
    rw [abs_div,abs_of_pos hd.log,div_le_iff₀ hd.log,one_mul]
    exact hp.le
  simp [multiplier,hs,CylinderOp.scalePoint,CylinderOp.pairOf,Strip.radius]

namespace Transform

lemma multiply (H : Fit δ (P₀ j) (𝓜 j) β ε h) (hu : Transform δ Γ P₀ 𝓜 ε h u₁ V₁)
    (hp : |p.1| < ε) :
    square 𝓜 h V₁ j (compress (𝓜 j) h p) =
      (𝓜 j).U p.1 p.2.1 * (β (tube δ (P₀ j) p)^2 * (u₁ (tube δ (P₀ j) p))^2) := by
  have ha := H.unit hp.le p.2.1
  unfold square
  by_cases ht : |(compress (𝓜 j) h p).1| < Rlog h
  · rw [mult_core H.model H.valid ht,expand_compact H.valid,hu.chart _ _ hp,H.weights _ hp.le]
    simp only [compress]
    field_simp
  · have he := hu.chart j p hp
    rw [hu.radial _ _ (le_of_not_gt ht)] at he
    have hz := (mul_eq_zero.mp he.symm).resolve_left ha.ne'
    simp [hu.radial _ _ (le_of_not_gt ht),hz]

theorem square_source (A : Assembly ν δ Γ U P₀ 𝓜 β)
    (H : ∀ j, Fit δ (P₀ j) (𝓜 j) β ε h) (hu : Transform δ Γ P₀ 𝓜 ε h u₁ V₁) :
    Transform δ Γ P₀ 𝓜 ε h (fun x => β x ^ 2 * (u₁ x)^2) (square 𝓜 h V₁) := by
  have hb : ContinuousOn β δ.closed := fun x hx => (A.weight.1 _ hx).continuousAt.continuousWithinAt
  refine ⟨(hb.pow 2).mul (hu.cont.pow 2),?_,?_,fun j _ hp => multiply (H j) hu hp⟩
  · intro x hx h
    simp [hu.off x hx h]
  · intro j p hp
    simp [square,hu.radial _ _ hp]

theorem cubic (A : Assembly ν δ Γ U P₀ 𝓜 β) (he : ε < δ.r₀) (hh : 0 < h)
    (H : ∀ j, Fit δ (P₀ j) (𝓜 j) β ε h)
    (hu : Transform δ Γ P₀ 𝓜 ε h u₁ V₁) (hv : Transform δ Γ P₀ 𝓜 ε h u₂ V₂) :
    density N h * (∫ x in δ.Ω, (u₁ x)^2 * u₂ x) = mass (square 𝓜 h V₁) V₂ := by
  rw [← pairing A he hh H (hu.square_source A H) hv,weighted,← integral_const_mul]
  apply setIntegral_congr_fun A.geometry.isOpen.measurableSet
  intro x hx
  have hp := A.weight.2.1 x (subset_closure hx)
  dsimp only
  field_simp

end Transform


end Corner.ChartMeasure
