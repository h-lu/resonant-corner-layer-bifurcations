module
public import Resonant.PairAxes.Split

@[expose] public noncomputable section
namespace Corner.PairAxes
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open CircleFrame
variable {z : E k} {u₁ u₂ : E m} {v₁ v₂ : E n}
open CenterRank HarmonicBlock
variable {D₀ : Cylinder} {ν₀ : Normal} {L₀ : Levels} {ψ : Traveling}
    {T : Fin 4 → Packet 1} {h : ℝ} {I : Set ℝ} {α β : ℂ}

def linear (T : Fin 4 → Packet 1) : E 4 →ₗ[ℝ] Packet 1 where
  toFun := packetSum T
  map_add' x y := by
    simp only [packetSum,PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [packetSum,PiLp.smul_apply,smul_assoc,Finset.smul_sum,RingHom.id_apply]

lemma frame (R : CenterRank.Selected ν₀ D₀ L₀ ψ h n m I) (hm : 0 < m)
    (he : MFrame ν₀ (single D₀) h I T) :
    ∃ F : E 4 →ₗ[ℝ] ℂ × ℂ, ∀ x, packetSum T x = two (0:Fin 1) m (ψ h n m) (F x) ∧
      ‖x‖^2 = 2*(‖(F x).1‖^2+‖(F x).2‖^2) := by
  choose a b ha hb using CenterBlocks.torus R hm he
  have hi := two_inj (0:Fin 1) hm (Quartic.travel R.cc.frame)
  refine ⟨{ toFun := fun x => (a x,b x), map_add' := ?_, map_smul' := ?_ },fun x => ⟨ha x,hb x⟩⟩
  · intro x y
    apply hi
    rw [map_add,← ha,← ha,← ha]
    exact (linear T).map_add _ _
  · intro c x
    apply hi
    rw [RingHom.id_apply,map_smul,← ha,← ha]
    exact (linear T).map_smul _ _

def spread (F : E 4 →ₗ[ℝ] ℂ × ℂ) : E 4 →ₗ[ℝ] E 2 × E 2 :=
  ((Real.sqrt 2) • plane.toLinearEquiv.toLinearMap.comp ((LinearMap.fst ℝ ℂ ℂ).comp F)).prod
    ((Real.sqrt 2) • plane.toLinearEquiv.toLinearMap.comp ((LinearMap.snd ℝ ℂ ℂ).comp F))

lemma spread_size (α : ℂ) : ‖Real.sqrt 2 • plane α‖^2 = 2*‖α‖^2 := by
  rw [norm_smul,mul_pow,plane.norm_map,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]

end Corner.PairAxes
