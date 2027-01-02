module
public import Resonant.PhaseLift.Root

@[expose] public noncomputable section
namespace Corner.PhaseLift
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open EndCriteria DilateField
variable {z : E k} {W : E k → E k} {f : PhaseEnergy} {σ : Angles → E k}
    {P : PhaseCoords k} {i : Fin 3}

lemma bijective {Y : Type} (hs : 0 < s) {f : Y → E k} (h : Function.Bijective f) :
    Function.Bijective (fun y => s • f y) := by
  refine ⟨(inject hs).comp h.1,fun z => ?_⟩
  obtain ⟨y,hy⟩ := h.2 (s⁻¹ • z)
  exact ⟨y,by dsimp; rw [hy,smul_inv_smul₀ hs.ne']⟩

def enlarge (s : ℝ) (P : PhaseCoords k) : PhaseCoords k := fun i θ v => s • P i θ v

lemma coord_aux {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Y → E k} {z : Y} (hs : 0 < s)
    (hc : ContDiffAt ℝ ∞ g z) (hb : Function.Bijective (fderiv ℝ g z)) :
    ContDiffAt ℝ ∞ (fun y => s • g y) z ∧
      Function.Bijective (fderiv ℝ (fun y => s • g y) z) := by
  refine ⟨(scalar k s).contDiff.contDiffAt.comp z hc,?_⟩
  have he := ((scalar k s).hasFDerivAt.comp z (hc.differentiableAt (by simp)).hasFDerivAt).fderiv
  erw [he]
  exact bijective hs hb

lemma phase (hs : 0 < s) (h : Potential Φ F r)
    (hp : PhaseReduction (pull s Φ) (actual s F) tor t (r/s) B C z f σ) :
    PhaseReduction Φ F tor t r B C (s • z) f (fun a => s • σ a) := by
  obtain ⟨δ,hδ,P,hp,hi⟩ := hp
  refine ⟨δ,hδ,enlarge s P,fun a ha b hb he => hp ha hb (inject hs he),fun i ha => ?_⟩
  obtain ⟨h₁,h₂⟩ := hi i ha
  refine ⟨fun j θ => ?_,fun θ => ?_⟩
  · ext1 v
    exact congrArg (fun x => s • x) (congrFun (h₁ j θ) v)
  obtain ⟨hσ,hf,hj,hg,hb⟩ := h₂ θ
  refine ⟨congrArg (fun x => s • x) hσ,hf,hj,hg.trans (zero hs),fun v hv => ?_⟩
  obtain ⟨hc,he,hr,hz,_,_,hn⟩ := hb v hv
  have hm := (DilateField.mem_strict hs).mpr hr
  exact ⟨(coord_aux hs hc he).1,(coord_aux hs hc he).2,hm,(inject hs).ne hz,h.smooth _ hm.le,
    h.grad _ hm.le,hn⟩

end Corner.PhaseLift
