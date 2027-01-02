module
public import Resonant.TubeWeight.Positive

@[expose] public noncomputable section
namespace Corner.TubeWeight
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N}   {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}
open Mixed Away
variable {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  {F : E N → Z₀} {f : ι → E N → Z₀} {b₀ : Bool}
open ChartDomain
open Locality
variable {d₂ : Data 2} {d₃ : Data 3} {D₂ : Set (E 2)} {D₃ : Set (E 3)}
  {f₃ : Revolution} {g₃ : Placement} {u₀ : Field N}

theorem extension (hd : Geometry δ) (hΓ : Label δ Γ) (hp : Pieces δ Γ P₀)
    (H : ∀ i, Layout δ (P₀ i) (𝓜 i)) :
    ∃ b, WeightNear δ P₀ 𝓜 b := by
  obtain ⟨u,hu⟩ := local_field hd hp H
  obtain ⟨a,ha,hw⟩ := common hd H
  obtain ⟨χ,hχ⟩ := Locality.cut hd hΓ (half_pos ha.1) (half_lt_self ha.1) ha.2
  let g := fun x => χ x * Real.log (u x)
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases he : x ∈ strip δ Γ a
    · have hs := Extends.on_strip hp H hu ha.2 hw he
      exact hχ.reg.contDiffAt.mul (hs.2.log hs.1.ne')
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hχ.off he] with y hy
    simp only [g,hy,Pi.zero_apply,zero_mul]
  have hl := (half_lt_self ha.1).trans ha.2
  refine ⟨Real.exp ∘ g,fun x _ => hg.exp.contDiffAt,fun _ _ => Real.exp_pos _,
    a/2,⟨half_pos ha.1,hl⟩,?_⟩
  intro i x φ t ht
  have hx : tube δ (P₀ i) (t,x,φ) ∈ strip δ Γ (a/2) :=
    ⟨_,piece_subset hp i ⟨(x,φ),rfl⟩,t,abs_le.mp ht.le,rfl⟩
  change Real.exp (χ (tube δ (P₀ i) (t,x,φ)) * Real.log (u (tube δ (P₀ i) (t,x,φ)))) = _
  rw [hχ.on _ hx,one_mul,hu i _ (ht.trans hl),Real.exp_log (hw t
    (ht.le.trans (half_lt_self ha.1).le) i x).1]

lemma curve (hd : Geometry d₂) (hD : Label d₂ D₂)
    (hp : Pieces d₂ D₂ (fun j x _ => (𝓜 j).γ x))
    (hm : ∀ j, PlaneModel ν d₂ (Set.range (𝓜 j).γ) (𝓜 j)) :
    ∃ b, WeightNear d₂ (fun j x _ => (𝓜 j).γ x) 𝓜 b := by
  apply extension hd hD hp
  intro j
  have he : image (fun x _ => (𝓜 j).γ x) = Set.range (𝓜 j).γ := by
    ext z
    exact ⟨fun ⟨p,h⟩ => ⟨p.1,h⟩,fun ⟨x,h⟩ => ⟨(x,0),h⟩⟩
  exact plane hd (he ▸ (hp.1 j).1) (hm j)

lemma torus {F₀ : Fin l → Revolution} {ρ₀ : Fin l → ℝ} {g₀ : Fin l → Placement}
    (hd : Geometry d₃) (hD : Label d₃ D₃) (hp : Pieces d₃ D₃ (fun j => Placed (𝓜 j) (g₀ j)))
    (hm : ∀ j, TorusFamily (F₀ j) ∧ ρ₀ j ∈ (F₀ j).I ∧ TorusModel ν (F₀ j) (ρ₀ j) (𝓜 j) ∧
      Realizes (F₀ j) (ρ₀ j) (g₀ j) d₃.q (Lap d₃.p)) :
    ∃ b, WeightNear d₃ (fun j => Placed (𝓜 j) (g₀ j)) 𝓜 b :=
  extension hd hD hp (fun j => toroidal hd (hp.1 j).1.1 (hm j).1 (hm j).2.1
    (hm j).2.2.1 (hm j).2.2.2)

end Corner.TubeWeight
