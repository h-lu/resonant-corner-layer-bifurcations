module
public import Resonant.ReverseTransfer.Margin

@[expose] public noncomputable section
namespace Corner.ReverseTransfer
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}
open Crossing Up
open StaticFrames Coverage
variable {D : Set (E N)} {P₀ : Feet N r₀} {α θ : ι → ℝ} {e₀ : ι → Fin k → Packet r₀} {b₀ : ι → Fin k → Field N} {S : ℝ}
open BandTransfer
variable {l₀ : ι → Fin m → ℝ} {f₀ : ι → Fin m → Field N}
    {w₀ y₀ : ι → Fin m → Packet r₀} {ℓ : ι → ℝ}

lemma divide {flat : Bool} (hd : Cost R flat δ) (L : ℝ)
    (he : ∀ᶠ i in R.l, 0 ≤ Λ i ∧ (R.h i ^ L)^2 * Λ i ≤ δ i) : Cost R flat Λ := by
  refine Cost.of_le ((hd.mul (RankOne.inv_power R L)).mul (RankOne.inv_power R L)) ?_
  filter_upwards [he,R.pos] with i hi hp
  rw [Real.norm_of_nonneg hi.1,Real.norm_eq_abs]
  have hh := Real.rpow_pos_of_pos hp L
  refine le_trans ?_ (le_abs_self _)
  field_simp
  linarith [hi.2]

lemma Tests.rest (ht : Tests R ν₀ 𝓜 l₀ w₀ y₀)
    (hs : ∀ᶠ i in R.l, Nonempty (Packets.System ν₀ 𝓜 (R.h i)))
    (hw : Valid R ν₀ 𝓜 S L k α θ)
    (hl : ∀ᶠ i in R.l, ∀ j, l₀ i j ∈ levels α θ i)
    (he : ∀ᶠ i in R.l, MFrame ν₀ 𝓜 (R.h i) (levels α θ i) (e₀ i)) (j : Fin m) :
    Cost R true (fun i => packetPair (Packets.project (e₀ i) (w₀ i j))
      (Packets.project (e₀ i) (w₀ i j))) := by
  apply divide (ht.error j) L
  filter_upwards [hs,hw,hl,he,ht.fields,R.pos] with i ⟨P⟩ hi hj hf hy hp
  exact ⟨PacketGap.positive_mass P.S (Packets.project_real hf.2.1 (hy j).1),
    PacketGap.off_band P hf (hy j).1 (hy j).2.1 (hy j).2.2
      (Real.rpow_pos_of_pos hp _).le fun _ _ hu hn => separate hi hu hn (hj j)⟩

lemma Tests.dimension (ht : Tests R ν₀ 𝓜 l₀ w₀ y₀)
    (hs : ∀ᶠ i in R.l, Nonempty (Packets.System ν₀ 𝓜 (R.h i)))
    (hw : Valid R ν₀ 𝓜 S L k α θ)
    (hl : ∀ᶠ i in R.l, ∀ j, l₀ i j ∈ levels α θ i) : ∀ᶠ _i in R.l, m ≤ k := by
  have h : ∀ᶠ i in R.l, ∃ e : Fin k → Packet r₀, ∃ _ : Unit,
      MFrame ν₀ 𝓜 (R.h i) (levels α θ i) e := by
    filter_upwards [hw,hs] with i hi ⟨P⟩
    obtain ⟨e,he,_⟩ := PacketFrame.basis P hi.2.2.2.1
    exact ⟨e,(),he⟩
  obtain ⟨e,_,he⟩ := select₂ h
  let z := fun i j => Packets.project (e i) (w₀ i j)
  have hb := ht.rest hs hw hl he
  apply AlmostFrame.rank_le (w := fun i j => Packets.coords (e i) (w₀ i j))
  intro j q
  refine Approx.trans (f₂ := fun i => packetPair (w₀ i j) (w₀ i q)) ?_ (ht.mass j q)
  refine ⟨(ht.mass j q).left,?_⟩
  have hh : Cost R true (fun i => packetPair (z i j) (z i q)) := by
    apply Cost.of_le (Rate.add (hb j) (hb q))
    filter_upwards [ht.fields,he,hs] with i hi hf ⟨P⟩
    rw [Real.norm_eq_abs]
    exact (PacketGap.cross P.S (Packets.project_real hf.2.1 (hi j).1)
      (Packets.project_real hf.2.1 (hi q).1)).trans (add_le_add (le_abs_self _) (le_abs_self _))
  refine ((Cost.zero R true).sub hh).congr ?_
  filter_upwards [ht.fields,he,hs] with i hi hf ⟨P⟩
  rw [AlmostFrame.dot,PacketGap.split_pair P.S hf (hi j).1 (hi q).1]
  dsimp only [z]
  abel

end Corner.ReverseTransfer
