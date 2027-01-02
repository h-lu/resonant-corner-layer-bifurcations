module
public import Resonant.ShapeTrial.Cancel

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

lemma sum_limited {ι : Type} (s : Finset ι) {a : ι → Window D → ℂ}
    (ha : ∀ i, Limited (a i)) : Limited (fun q => ∑ i ∈ s, a i q) := by
  choose C hc h using ha
  refine ⟨(∑ i ∈ s, C i)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => (hc i).le) one_pos,fun q => ?_⟩
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => h i q)).trans
    (le_add_of_nonneg_right zero_le_one))


lemma energy (H : ShapeFlow.Series v I W A e) (n : ℕ) :
    ∃ C > 0, ∀ q : Window D, ‖correction e n q‖ ≤ C*q.h^2 := by
  let b := fun i (q : Window D) => (q.t:ℂ)^i * e (i+1) q.p
  have hh (i : ℕ) : Limited (b i) := (step_limited i).mul (limited (H.energy _) D)
  obtain ⟨C,hC,h⟩ := sum_limited (Finset.range n) hh
  refine ⟨C,hC,fun q => ?_⟩
  rw [correction,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le,mul_comm C]
  exact mul_le_mul_of_nonneg_left (h q) (sq_nonneg _)

lemma approximate (hv : Calibrated v) (hp : ∀ i, Acts I (W i))
    (H : ShapeFlow.Series v I W A e) (n : ℕ) :
    ∃ X : Window D → Wave, Bundle X ∧ ∀ q,
      radial v (partialWave A (n+1) q) + (q.h:ℂ) • power W (n+1) q (partialWave A (n+1) q) -
        correction e n q • partialWave A (n+1) q = (q.t:ℂ)^(n+1) • X q := by
  refine ⟨_,leftover_ok (reduced_ops hp H) H.amp n,fun q => ?_⟩
  rw [← residual hv hp H q n,reduce,add_sub_assoc]

end Corner.ShapeTrial
