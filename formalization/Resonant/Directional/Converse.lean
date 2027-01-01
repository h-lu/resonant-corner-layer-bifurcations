module
public import Resonant.Directional.Inputs

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {d : Data N} {U F : Family N} {χ : RealChart N}
  {φ ψ g : Field N} {u v w : X B} {i : ℕ} {h H a b δ r t x y μ L A₀ T p K β : ℝ}


lemma converse {e z : X B} (m : LineAt h z b v r) (hp : z = pot (h^3) u)
    (hs : pair B v (w - x • v) = 0)
    (he : Acts h u w (a • v - (e + w^2))) :
    FixedGraph (right h z b v) v e x w ∧ a = scalar b v e w x := by
  have hv := m.mode hp
  have ht := hv.symm he m.time
  rw [map_sub,map_smul,smul_eq_mul,m.unit,mul_one,sub_eq_zero] at hs
  rw [map_smul,smul_apply,map_sub,map_smul,smul_eq_mul,smul_eq_mul,m.unit,mul_one,hs] at ht
  have ha : a = b*x + pair B v (e + w^2) := (sub_eq_iff_eq_add.mp ht.symm)
  refine ⟨fixed_iff.mpr (m.identify hp (by
    rw [map_sub,map_smul,smul_eq_mul,m.unit,mul_one,hs,sub_self]) ?_),ha⟩
  have hh := he.sub (hv.smul x)
  rw [ha,add_smul,smul_smul,mul_comm x b] at hh
  rw [remove_apply,map_neg,neg_smul]
  convert hh using 1
  abel

namespace Slice
variable (s : Slice B d U χ H L T t)
include s

lemma projected (hx : |x| ≤ H^T) :
    Acts (B := s.physical) (timeH H t) s.regular.spectrum.base (waveD B χ t x)
      (χ.G t x • vecD B χ t - (errD B d U H t + waveD B χ t x ^ 2)) := by
  have h := s.graph hx
  refine Acts.of_classical s.time (s.common.classical.mp (s.wave_classical hx))
    s.regular.spectrum.base_eq (s.wave_real hx) ?_
  intro y hy
  have he := h.2.2.2.1 y (s.common.domain.symm ▸ hy)
  rw [← s.common.apply]
  change P d _ _ _ _ + residual d U (timeH H t) y + (χ.w t x y)^2 = χ.G t x * χ.ψ t y at he
  change ↥B.d.closed at y
  change P d _ _ _ _ = χ.G t x * vecD B χ t y - (errD B d U H t y + waveD B χ t x y ^ 2)
  rw [← s.vec_real y,← s.err_real y,← s.wave_real hx y]
  rw [eq_sub_iff_add_eq,← add_assoc]
  exact he

lemma orth (hx : |x| ≤ H^T) :
    pair s.physical (vecD B χ t) (waveD B χ t x - x • vecD B χ t) = 0 := by
  have h := (s.graph hx).2.1
  rw [s.common.pairing] at h
  have he : Realizes B (χ.z t x) (waveD B χ t x - x • vecD B χ t) := by
    have hw := (s.wave_real hx).sub (s.vec_real.smul x)
    rwa [RealChart.w,add_sub_cancel_left] at hw
  exact (pair_rep (B := s.physical) (f := χ.ψ t) (g := χ.z t x) s.vec_real he).trans h

lemma fixed (hx : |x| ≤ H^T) :
    FixedGraph (opD B d U χ H t) (vecD B χ t) (errD B d U H t) x (waveD B χ t x) ∧
    χ.G t x = scalar (χ.b t) (vecD B χ t) (errD B d U H t) (waveD B χ t x) x := by
  have hv : Realizes s.physical (χ.ψ t) (vecD B χ t) := s.vec_real
  have h := converse (s.isolation hv) s.regular.potential (s.orth hx) (s.projected hx)
  rw [s.op_eq]
  refine ⟨h.1,h.2.trans ?_⟩
  unfold scalar
  rw [show pair s.physical = pair B from pair_alter s.mean]
  rfl

end Slice
end Corner.Directional
