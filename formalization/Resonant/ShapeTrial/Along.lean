module
public import Resonant.ShapeTrial.Test

@[expose] public noncomputable section
namespace Corner.ShapeTrial
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeAmp ShapeFlow ShapePencil
open ShapeODE (Profile Sector Growing)
open Ripple (Limited radial radial_ground)
open ShapeZone (step momentum)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p : Plane}
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.Block v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}
variable {D : Slab I} {q : Window D} {X Y : Window D → Wave} {d r₀ : Window D → ℂ}
variable {D₀ : Slab (interior B.K)} {X₀ : Window D₀ → Wave}

open ShapeZone (Zone)
open ShapeCount (Ready)
variable {ι : Type} {R : Away.Regime ι} {d₁ : ι → ℝ} {N M₀ : ι → ℕ} {γ D₁ : ℝ}

def poly (A : Terms) (n : ℕ) (ρ h : ℝ) (l : ℕ) :=
  Triangular.eval n (step ρ l:ℂ) (fun i => A i (ρ,momentum ρ h l))

def approx (A : Terms) (n : ℕ) (ρ h : ℝ) (l : ℕ) :=
  ShapeFrame.spin l (poly A n ρ h l)

def slab (H : Ready B K S γ D₁ ε) : Slab (interior B.K) :=
  ⟨K,ShapeZone.ceiling v γ,H.compact,H.inside,
    fun _ hr => ShapeAngle.pos B.family (B.inside (interior_subset (H.inside hr)))⟩

lemma windows (H : Ready B K S γ D₁ ε) (J : Zone v K γ d₁ R N M₀) :
    ∀ᶠ i in R.l, ∃ q : Window (slab H), q.ρ = d₁ i ∧ q.h = R.h i ∧ q.n = N i := by
  filter_upwards [J.shape,R.down.eventually (Ioc_mem_nhdsGT one_pos),
    J.nonzero,(J.step_zero H).eventually (ge_mem_nhds one_pos),J.k_le] with i hr hh hn ht hk
  exact ⟨⟨_,_,_,hr,hh.1,hh.2,hn,ht,hk⟩,rfl,rfl,rfl⟩

theorem along (H : Ready B K S γ D₁ ε) (J : Zone v K γ d₁ R N M₀)
    (hZ : ShapePeel.Expansion B Z) (ha : ShapeFlow.Series v (interior B.K) (powers Z) A e)
    (n : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ i in R.l, Quality B S (d₁ i) (R.h i) (N i)
      (approx A (n+2) (d₁ i) (R.h i) (N i)) c C (step (d₁ i) (N i)^(n+2)) := by
  obtain ⟨c,hc,C,hC,he⟩ := sequence (D₀ := slab H) hZ H.ground.potential ha n
  rw [limit,eventually_comap] at he
  have hu : Tendsto (fun i => c*step (d₁ i) (N i)) R.l (𝓝 0) := by
    simpa using (J.step_zero H).const_mul c
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [windows H J,R.down.eventually he,
    hu.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with i hq hh ht
  obtain ⟨q,hρ,hh',hn⟩ := hq
  rw [← hρ,← hn] at ht
  rw [← hρ,← hh',← hn]
  exact hh q hh' ht

end Corner.ShapeTrial
