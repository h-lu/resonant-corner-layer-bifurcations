module
public import Resonant.ShellPerturb.Index

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}


structure Band (A : Resolution B h u) (n : ℕ) (μ r : ℝ) : Prop where
  left : ∀ i, i < n → A.val i + 3*r ≤ μ
  center : |A.val n-μ| ≤ r

def Test (μ r ξ γ ρ b x : ℝ) :=
  |b-μ| ≤ r →
    (b-ξ < γ/8 → 1/2 < x^2 ∧ |b-ξ| ≤ γ/32) ∧
    (γ/8 ≤ b-ξ → |x| ≤ ρ)

lemma Band.select {A : Resolution B h u}
    (hs : Band A n μ r) (hg : 0 < γ) (hr : γ ≤ r)
    (hc : |ξ-μ| ≤ r/4)
    (hp : ContinuousOn φ B.d.closed) (hm : Pairing B.d φ φ = 1)
    (ht : ∀ i, Test μ r ξ γ ρ (A.val i) (Pairing B.d (A.fields i) φ))
    (he : ∃ i, |A.val i-μ| ≤ r ∧ ρ < |Pairing B.d (A.fields i) φ|) :
    Isolated A n (γ/16) ∧ 1/2 < Pairing B.d (A.fields n) φ ^ 2 ∧ |A.val n-ξ| ≤ γ/32 := by
  obtain ⟨i,hi,hx⟩ := he
  have hi' : A.val i - ξ < γ/8 := lt_of_not_ge fun h => hx.not_ge ((ht i hi).2 h)
  have hn : n ≤ i := by
    by_contra! h
    linarith [hs.left _ h,(abs_le.mp hi).1]
  have hu := (ht n hs.center).1 (by linarith [show A.val n ≤ A.val i from A.spec.mono hn])
  refine ⟨⟨fun j hj => ?_,fun j hj => ?_⟩,hu⟩
  · linarith [hs.left _ hj,(abs_le.mp hs.center).1]
  by_cases hb : A.val j-μ ≤ r
  · have hb' : |A.val j-μ| ≤ r :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hs.center).1,show A.val n ≤ A.val j from A.spec.mono hj.le],hb⟩
    have hv : γ/8 ≤ A.val j - ξ := le_of_not_gt fun h =>
      hj.ne (exclusive A hp hm hu.1 ((ht j hb').1 h).1)
    linarith [(abs_le.mp hu.2).2]
  linarith [(abs_le.mp hu.2).2,(abs_le.mp hc).2]


end Corner.ShellPerturb
