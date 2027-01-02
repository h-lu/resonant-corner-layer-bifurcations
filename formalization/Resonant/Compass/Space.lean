module
public import Resonant.Compass.Plane

@[expose] public noncomputable section
namespace Corner.Compass
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Quartic Doublet
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {p : PhaseFamily}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : H}
  {d₁ : Data 2} {D : Set (E 2)}


structure Space (v : Normal) (M : Cylinder) (L : Levels) (h : ℝ) (n m : ℕ) (e d : Wave) : Prop
    extends Quartic.Duo e d where
  left : CMode v M h m (L h n m false) e
  right : CMode v M h m (L h n m true) d
  spans : ∀ σ f, CMode v M h m (L h n m σ) f → Spans e d f

lemma space (H : BandAt v M S L c C h) (hn : NearEnergy v M L c h n 0) :
    ∃ e d, Space v M L h n 0 e d := by
  let B := H.valid.bound S
  obtain ⟨R⟩ := resolve (B.problem 0)
  have hj := H.cluster hn R
  choose b hb hr using (B.data H.scale 0).entry R (Orbit.regular B 0)
  have he (σ : Bool) : CMode v M h 0 (L h n 0 σ) (b (Passage.ix n σ)) := by
    have ht := H.labels n 0 σ
    rw [OpTime.read_level H.scale B R (a := L h n 0 σ) (n := Passage.ix n σ) (by
      rw [Passage.ix,Nat.sub_add_cancel (Azimuth.index_pos ..)]
      exact ht)]
    exact hb _
  have ha := (H.toFine.adjacent hn).1
  have hf : Passage.ix n false ≠ Passage.ix n true := by
    rw [Passage.ix_low ha,Passage.ix_high ha]
    omega
  have E : Quartic.Duo (b (Passage.ix n false)) (b (Passage.ix n true)) :=
    ⟨(he false).1,(he true).1,(he false).2.1,(he true).2.1,orth_fields R.basis hr _ _ hf⟩
  refine ⟨_,_,E,he false,he true,fun σ f h₁ => ?_⟩
  have hg : (B.problem 0).Eigen (L h n 0 σ) (Meridian.lift S h₁.1) :=
    (((B.data H.scale 0).classical h₁.1).mp h₁).2
  exact covering h₁.1 E (hr _) (hr _) (hj.inside hg (H.inside hn σ))

lemma star_scale (α : ℂ) (f : Wave) : star (α • f) = conj α • star f := by
  funext z x
  simp only [Pi.star_apply,Pi.smul_apply,smul_eq_mul,Complex.star_def,map_mul]

lemma Space.closed (H : Space v M L h n m e d) (hu : Spans e d u) : Spans e d (star u) := by
  obtain ⟨α,β,rfl⟩ := hu
  obtain ⟨a,b,ha⟩ := H.spans _ _ (reflected H.left)
  obtain ⟨c,d',hc⟩ := H.spans _ _ (reflected H.right)
  refine ⟨conj α*a+conj β*c,conj α*b+conj β*d',?_⟩
  rw [star_add,star_scale,star_scale,ha,hc,smul_add,smul_add,add_smul,add_smul]
  simp only [smul_smul]
  abel


end Corner.Compass
