module
public import Resonant.ShapeTrial.Phase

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

def mixed (q : Window D) (f g : Wave) := bracket (star (q.mode f)) (q.mode g)

lemma exchange (hf : rapidWave f) (hg : rapidWave g) (q : Window D) :
    mixed q f g = mixed q g f :=
  Corner.Orientation.flipped (q.mode_rapid hf) (q.mode_rapid hg)

lemma right (hf : rapidWave f) (hg : rapidWave g) (q : Window D) :
    bracket (star (q.mode f)) (dx (q.mode g)) =
      (Complex.I * (q.n:ℂ)) * mixed q f g + mixed q f (dx g) := by
  have h₁ := star_rapid (q.mode_rapid hf)
  have h₂ := q.mode_rapid hg
  have h₃ := q.mode_rapid (dx_rapid hg)
  rw [q.dx_mode hg,q.add,q.scale,Quartic.bracket_add h₁ (smul_rapid h₂ _) h₃,
    Quartic.bracket_mul h₁ h₂]
  rfl

lemma parts (hf : rapidWave f) (hg : rapidWave g) (q : Window D) :
    (2*Complex.I*(q.n:ℂ)) * mixed q f g =
      -(mixed q g (dx f) + mixed q f (dx g)) := by
  have h₁ := q.mode_rapid hf
  have h₂ := q.mode_rapid hg
  have he := parts_x (star_rapid h₁) h₂
  rw [Flux.dx_star h₁,Corner.Orientation.flipped (dx_rapid h₁) h₂,
    right hg hf,right hf hg,exchange hg hf] at he
  linear_combination he

lemma rate (hf : rapidWave f) (hg : rapidWave g) (q : Window D) :
    ‖mixed q f g‖ ≤ (q.ρ/2) * q.t * (‖mixed q g (dx f)‖ + ‖mixed q f (dx g)‖) := by
  have he := congrArg norm (parts hf hg q)
  simp only [norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_I,mul_one,
    Complex.norm_natCast] at he
  have hr := q.shape_pos
  have hn : 0 < (q.n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero q.nz
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*q.n by positivity)
  refine (he.le.trans (norm_add_le ..)).trans_eq ?_
  unfold Window.t step
  field_simp

lemma shape_bound (D : Slab I) : ∃ C > 0, ∀ q : Window D, q.ρ/2 ≤ C := by
  obtain ⟨C,hC⟩ := D.compact.isBounded.exists_norm_le
  refine ⟨|C|+1,by positivity,fun q => ?_⟩
  have hu : q.ρ ≤ C := by simpa [Real.norm_of_nonneg q.shape_pos.le] using hC _ q.mem
  linarith [le_abs_self C,q.shape_pos]

theorem oscillatory (ho : IsOpen I) (hx : Bundle X) (hy : Bundle Y) (n : ℕ) :
    ∃ C > 0, ∀ q : Window D, ‖mixed q (X q) (Y q)‖ ≤ C*q.t^n := by
  induction n generalizing X Y with
  | zero =>
    obtain ⟨A,hA,h₁⟩ := bounded hx
    obtain ⟨B,hB,h₂⟩ := bounded hy
    refine ⟨A*B,by positivity,fun q => ?_⟩
    have ht := Quartic.norm_bound (star_rapid (q.mode_rapid (hx.rapid q)))
      (q.mode_rapid (hy.rapid q))
    rw [Packets.waveNorm_star] at ht
    rw [pow_zero,mul_one]
    exact ht.trans (mul_le_mul (h₁ q) (h₂ q) (Quartic.wave_nonneg _) hA.le)
  | succ n ih =>
    obtain ⟨A,hA,h₁⟩ := ih hy (hx.act (Acts.angle ho).op)
    obtain ⟨B,hB,h₂⟩ := ih hx (hy.act (Acts.angle ho).op)
    obtain ⟨C,hC,hc⟩ := shape_bound D
    refine ⟨C*(A+B),by positivity,fun q => ?_⟩
    refine (rate (hx.rapid q) (hy.rapid q) q).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hc q) q.t_pos.le)
      (add_le_add (h₁ q) (h₂ q)) (by positivity) (mul_nonneg hC.le q.t_pos.le)).trans_eq ?_
    ring

end Corner.ShapeTrial
