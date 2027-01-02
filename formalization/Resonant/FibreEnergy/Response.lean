module
public import Resonant.FibreInverse.Growth

@[expose] public noncomputable section
namespace Corner.FibreEnergy
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Nonlinear Folds Reduce Cluster Away Isolate JetEnergy
open FibreAction FibreBase LogBounds
variable {ι : Type} {R : Regime ι} {N n m k l : ℕ} {B : Base N}
    {β : Weight B} {G : Symmetries B} {U : Family N}
    {v : Normal} {S : Meridian.Scale} {M : Fin l → Cylinder}
    {a b c h t d L K : ℝ} {u w p q : X B} {x y : E n} {T Z : Frame B n}
    {α θ σ : ι → ℝ} {δ : Bool} {W P Q H₀ : ι → X B}
    {F Z₀ : ι → Frame B n} {ξ η : ι → E n}
    {e : ι → Fin n → Packet l} {J : ι → Packet l → X B}
    {r₀ r₁ : ι → Packet l} {I : ι → Set ℝ}
open PacketBounds (Tame)
open BandRank (Minimum)
open FibreTrial (scalar)
open FibreFrame
open FibreSpectrum (Surplus)
open SlowScale (Decides)
open DirectTransfer (embed)
open FibreInverse
variable {D : Solver G} {A : ι → Solver G} {V₀ V₁ V₂ : ι → X B}
    {c₀ : Line} {Φ : E n → ℝ} {Ψ : ι → E n → ℝ}


/-- Acts on fixed sources. Its value off the fixed space is only used to totalize the notation. -/
def solve (G : Symmetries B) (D : Solver G) (p : X B) : X B :=
  if hp : p ∈ G.fixed then D ⟨p,hp⟩ else 0

lemma solve_eq (D : Solver G) (hp : p ∈ G.fixed) :
    solve G D p = (D ⟨p,hp⟩ : X B) := by simp [solve,hp]

lemma solve_mem (G : Symmetries B) (D : Solver G) (p : X B) : solve G D p ∈ G.fixed := by
  unfold solve
  split
  · exact Subtype.coe_prop _
  · exact G.fixed.zero_mem

lemma solve_add (D : Solver G) (hp : p ∈ G.fixed) (hq : q ∈ G.fixed) :
    solve G D (p+q) = solve G D p + solve G D q := by
  rw [solve_eq D (G.fixed.add_mem hp hq),solve_eq D hp,solve_eq D hq]
  exact congrArg Subtype.val (map_add D (⟨p,hp⟩ : G.fixed) ⟨q,hq⟩)

lemma solve_sub (D : Solver G) (hp : p ∈ G.fixed) (hq : q ∈ G.fixed) :
    solve G D (p-q) = solve G D p - solve G D q := by
  rw [solve_eq D (G.fixed.sub_mem hp hq),solve_eq D hp,solve_eq D hq]
  exact congrArg Subtype.val (map_sub D (⟨p,hp⟩ : G.fixed) ⟨q,hq⟩)

lemma solve_smul (D : Solver G) (hp : p ∈ G.fixed) (s : ℝ) :
    solve G D (s • p) = s • solve G D p := by
  rw [solve_eq D (G.fixed.smul_mem s hp),solve_eq D hp]
  exact congrArg Subtype.val (map_smul D s (⟨p,hp⟩ : G.fixed))

lemma solves (hi : Inverts G β h c u T D) (hp : p ∈ G.fixed) :
    Penal β h c u T (solve G D p) p := by
  rw [solve_eq D hp]
  exact (hi _ ⟨p,hp⟩).2 rfl

lemma test_symm {u' : X B} (hh : 0 < h) (hw : Penal β h c u T w p) (hz : Penal β h c u T q u') :
    β.mass p q = β.mass w u' := by
  have he := Acts.symm hw hz hh
  rw [← β.mass_left, Folds.pair_comm w,← β.mass_left,map_sub,ContinuousLinearMap.sub_apply,
    map_sub,ContinuousLinearMap.sub_apply] at he
  have hm : β.mass (T (dual β c T w)) q = β.mass (T (dual β c T q)) w := by
    rw [Cluster.adjoint,Cluster.adjoint,dual,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_left,real_inner_comm]
  rw [hm] at he
  rw [β.comm w]
  exact sub_left_inj.mp he

end Corner.FibreEnergy
