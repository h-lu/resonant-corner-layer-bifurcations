module
public import Resonant.PacketMaps.TensorTerms
public import Resonant.Polarization.Average

@[expose] public noncomputable section
namespace Corner.PacketMaps
open Set Filter Topology MeasureTheory Meridian Packets PacketFrame
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : E k}
  {S : Scale} {P : Packets.System v M h}

variable {d : Data N} {U : Family N} {b₀ : Field N} {C : ClusterChart N k} {ε : ℝ}

lemma agree (P : Packets.System v M h) (hF : MFrame v M h A e) (hc : CoversNull v M h A)
    {q q' : ℕ → ℝ} (h₁ : ModelCoefficients v M h e x q)
    (h₂ : ModelCoefficients v M h e x q') (j : ℕ) (hj : j ≤ 4) : q j = q' j := by
  obtain ⟨h₀,h₁',h₂',h₃,Y,hY,h₄⟩ := h₁
  obtain ⟨g₀,g₁,g₂,g₃,Z,hZ,g₄⟩ := h₂
  obtain ⟨_,_,_,hu,_⟩ := P.inverse hF hc x
  have he := (hu Y hY).trans (hu Z hZ).symm
  subst Z
  interval_cases j
  · exact h₀.trans g₀.symm
  · exact h₁'.trans g₁.symm
  · exact h₂'.trans g₂.symm
  · exact h₃.trans g₃.symm
  · exact h₄.trans g₄.symm

lemma error_mono (he : EnergyError v d U M b₀ h e C ε) (ha : ε ≤ a) :
    EnergyError v d U M b₀ h e C a := by
  intro x hx
  obtain ⟨m,hm,hs⟩ := he x hx
  exact ⟨m,hm,fun j hj => (hs j hj).trans ha⟩

theorem matched (P : Packets.System v M h) (hF : MFrame v M h A e) (hc : CoversNull v M h A)
    (hs : ContDiffAt ℝ ∞ (fun x => graphEnergy d U b₀ (density N) h (C.w 0 x)) 0)
    (he : EnergyError v d U M b₀ h e C ε) :
    EnergyError v d U M b₀ h e C (4096 * ε) ∧ TaylorMatch v d U M b₀ h e C (4096 * ε) := by
  have hp : 0 ≤ ε := by
    obtain ⟨m,_,hm⟩ := he 0 (by simp)
    exact (abs_nonneg _).trans (hm 0 (by decide))
  let T := terms P hF hc
  refine ⟨error_mono he (by linarith),hs,fun j => Polarization.average (T j),?_,?_⟩
  · intro x
    simp_rw [Polarization.diagonal]
    exact coefficients P hF hc x
  · intro j hj
    refine ⟨Polarization.symmetric _,Polarization.coefficient hs hj (T j) hp (fun x hx => ?_)⟩
    obtain ⟨q,hq,ht⟩ := he x hx
    have hd := ht j hj
    rw [agree P hF hc hq (coefficients P hF hc x) j hj] at hd
    exact hd

lemma covers_null (hh : 0 < h) (hc : Covers v M h a b t) : CoversNull v M h (Icc a b) :=
  fun w hw => hc _ _ hw (by rw [abs_zero]; positivity)

end Corner.PacketMaps
