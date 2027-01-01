module
public import Resonant.ShapeTrial.Cross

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

theorem test (hv : Calibrated v) (ho : IsOpen I) (H : ShapeFlow.Series v I W A e) (n : ℕ) :
    ∃ C > 0, ∀ q : Window D, C*q.t ≤ 1/8 →
      Corner.Orientation.Test (q.mode (Ripple.ground v)) (wave A (n+2) q) (C*q.t^(n+2)) ∧
      1/2 ≤ waveNorm (wave A (n+2) q)^2 := by
  obtain ⟨R,hR,h₁⟩ := unit (D := D) hv ho H (n+1)
  have hx := amp (D := D) H.amp (n+2)
  obtain ⟨T,hT,h₂⟩ := oscillatory ho hx hx (n+2)
  obtain ⟨L,hL,h₃⟩ := near (D := D) H (n+1)
  refine ⟨R+T+L,by positivity,fun q hq => ?_⟩
  have hn := (h₃ q).trans ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (add_pos hR hT).le) q.t_pos.le).trans hq)
  have hu := (h₁ q).trans (mul_le_mul_of_nonneg_right
    (show R ≤ R+T+L by linarith) (pow_nonneg q.t_pos.le _))
  have hm : (R+T+L)*q.t^(n+2) ≤ 1/8 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hq
    simpa only [pow_one] using pow_le_pow_of_le_one q.t_pos.le q.slow (show 1 ≤ n+2 by omega)
  refine ⟨⟨q.mode_rapid (Ripple.ground_ok hv),ShapeFrame.seed_norm hv q.n,wave_rapid H _ q,hn,
    orientation hv H _ q hn,hu,?_⟩,by linarith [abs_le.mp (hu.trans hm)]⟩
  exact (h₂ q).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg q.t_pos.le _))

structure Quality (B : ShapeStrip.Block v P) (S : Scale) (ρ h : ℝ)
    (n : ℕ) (f : Wave) (c C ε : ℝ) : Prop where
  test : Corner.Orientation.Test (ShapeFrame.seed v n) f (c*ε)
  trial : ∃ a G, |a-(-v.a + momentum ρ h n ^ 2)| ≤ C*h^2 ∧
    Flux.Trial v (B.Y ρ) S h 1 a (C*ε) f G

theorem sequence (hZ : ShapePeel.Expansion B Z) (hs : S.L.potential = v.lower)
    (H : ShapeFlow.Series v (interior B.K) (powers Z) A e) (n : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ q in limit D₀, c*q.t ≤ 1/8 →
      Quality B S q.ρ q.h q.n (wave A (n+2) q) c C (q.t^(n+2)) := by
  obtain ⟨c,hc,he⟩ := test (D := D₀) B.cal isOpen_interior H n
  obtain ⟨C,hC,ht⟩ := trial (D₀ := D₀) hZ hs H n
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [ht] with q hq hh
  exact ⟨(he q hh).1,hq (he q hh).2⟩

end Corner.ShapeTrial
