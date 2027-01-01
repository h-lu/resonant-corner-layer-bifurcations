module
public import Resonant.ArcTest.Propagate

@[expose] public noncomputable section
namespace Corner.ShapeCount
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}


open AngularTest (Sample)
open SmallEnergy (Close State)
variable {A E₀ : ℝ} {d : ℝ → ℂ}

lemma choose (H : SmallEnergy.Close v S M h m γ C D)
    (hm : ModelSmooth M) (hD : Rungs.constant M ≤ D)
    (he : GroundForm.Estimates h E₀ k (Strip.correction S M h))
    (hu : SmallBand.Triple S M h m) (a b : ℝ) :
    ∃ d, AngularTest.Sample v S γ C D (SmallEnergy.cap S γ C D) E₀ k M h m d ∧ d a = 0 ∧ d b = 0 := by
  obtain ⟨u,U,H',hU,hr,ha,hb⟩ := hu.choose H.valid a b
  obtain ⟨f,w,rfl,hf,hf',hw,hv⟩ := GroundSlice.split hr hU
  have ht : SmallEnergy.State v S M h m γ C D f w := ⟨H,hf',hw,H'⟩
  exact ⟨_,⟨hm,hD,he,SmallBand.circular S hU,f,w,ht,ht.sizes,hf,hv⟩,ha,hb⟩

lemma inside (hs : ArcTest.Short c r) :
    ArcTest.left r ∈ AngularLimit.arc ∧ ArcTest.right r ∈ AngularLimit.arc := by
  simp only [AngularLimit.arc,mem_Icc,ArcTest.left,ArcTest.right,ArcTest.mid]
  exact ⟨⟨by linarith [hs.pos,hs.inside],by linarith [hs.pos,hs.inside]⟩,
    by constructor <;> linarith [hs.pos,hs.inside]⟩

theorem exclude (v : Normal) (S : Scale) (γ : ℝ) (hc : 0 < C) (hd : 0 < D)
    (E₀ : ℝ) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ M m, SmallEnergy.Close v S M h m γ C D → ModelSmooth M →
      Rungs.constant M ≤ D → GroundForm.Estimates h E₀ k (Strip.correction S M h) →
      ¬ SmallBand.Triple S M h m := by
  obtain ⟨r,hr⟩ := ArcTest.short (AngularTest.cost_nn v S γ hc hd)
  by_contra hn
  have he := not_eventually.mp hn
  push Not at he
  obtain ⟨time,ht,hm⟩ := exists_seq_forall_of_frequently he
  choose Y m hu hs hd' hg hx using hm
  choose d h₁ h₂ h₃ using fun i =>
    choose (hu i) (hs i) (hd' i) (hg i) (hx i) (ArcTest.left r) (ArcTest.right r)
  obtain ⟨ha,hb⟩ := inside hr
  obtain ⟨d₀,H,hp,hq,x,hx',hne⟩ := AngularLimit.candidate h₁ ht ha hb (fun n => ⟨h₂ n,h₃ n⟩)
  exact hne (ArcTest.vanishes H hr hp hq x hx')

end Corner.ShapeCount
