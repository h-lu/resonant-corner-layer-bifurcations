module
public import Resonant.ShapePulse.Basic

@[expose] public noncomputable section
namespace Corner.ShapePulse
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open NormalODE ShapeODE
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ σ D : ℝ} {l k m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {f g : Line} {X Y : ℝ → Line} {m₀ m₁ : ℤ}

lemma size_slice (hf : Size (Sector I) σ m₀ F) (hr : ρ ∈ I) :
    Size univ σ m₀ (fiber F ρ) := by
  intro K _ hc
  have h : (fun x => (ρ,x)) '' K ⊆ Sector I :=
    image_subset_iff.mpr fun _ _ => ⟨hr,trivial⟩
  obtain ⟨C,hC,hb⟩ := hf _ h (hc.image (continuous_const.prodMk continuous_id))
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with t ht x hx
  exact ht _ (mem_image_of_mem _ hx)

lemma rates_slice (hf : Reg (Sector I) F) (he : Rates (Sector I) σ m₀ F n) (hr : ρ ∈ I) :
    Rates univ σ m₀ (fiber F ρ) n := by
  induction n generalizing F with
  | zero => exact size_slice he hr
  | succ n ih =>
    refine ⟨size_slice he.1 hr,fun e => ?_⟩
    have hp : pd (fiber F ρ) e = fiber (pd F (0,e)) ρ := by
      funext x z
      have hs := (hf.at_s (x := (ρ,x)) ⟨hr,trivial⟩ z).differentiableAt (by simp)
      have ht := ((hasFDerivAt_const (𝕜 := ℝ) ρ x).prodMk (hasFDerivAt_id x))
      exact DFunLike.congr_fun (hs.hasFDerivAt.comp x ht).fderiv e
    rw [hp]
    exact ih (hf.dir _) (he.2 _)

lemma both_slice (hf : Both (Sector I) m₀ F) (hr : ρ ∈ I) :
    Both univ m₀ (fiber F ρ) := by
  intro σ hs j
  have h := hf σ hs j
  refine ⟨fun x _ z => ?_,fun n => rates_slice h.reg (h.rates n) hr⟩
  exact (h.reg (ρ,x) ⟨hr,trivial⟩ z).comp (f := fun p : Plane => ((ρ,p.1),p.2))
    (x,z) ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)

lemma symbolic (hf : Growing I m₀ F) (hr : ρ ∈ I) :
    Envelope.Symbolic m₀ (fiber F ρ) :=
  ⟨both_slice hf.both hr,hf.periodic ρ hr⟩

lemma Pulse.slice (hf : Pulse I F) (hr : ρ ∈ I) : Envelope.Pulse (fiber F ρ) :=
  ⟨fun m => (symbolic (hf.sym m) hr).1,(hf.sym 0).periodic _ hr⟩

lemma Light.slice (hf : Light I F) (hr : ρ ∈ I) : Falloff.Light (fiber F ρ) := by
  refine ⟨hf.toPulse.slice hr,fun b hb => ?_⟩
  obtain ⟨C,hC,h⟩ := hf.fast {ρ} (singleton_subset_iff.mpr hr) isCompact_singleton _ hb
  exact ⟨C,hC,h ρ rfl⟩

lemma deriv_fiber (F : Profile) (ρ : ℝ) :
    fiber (rd F 1) ρ = Envelope.normal (fiber F ρ) := by
  funext x z
  simp [fiber,rd,Envelope.normal]

lemma angle_fiber (hf : Growing I m₀ F) (hr : ρ ∈ I) :
    fiber (tangent F) ρ = Envelope.circle (fiber F ρ) :=
  funext fun x => funext fun z => (hf.dx hr x z).deriv.symm

end Corner.ShapePulse
