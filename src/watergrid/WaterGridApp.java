package watergrid;

import java.io.File;
import java.io.FileWriter;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.LinkedList;
import java.util.List;
import java.util.PriorityQueue;
import java.util.Queue;
import java.util.Scanner;
import java.util.Stack;

public class WaterGridApp {
    static Scanner sc = new Scanner(System.in);

    static PipelineBST pipelineTree = new PipelineBST();
    static UsageAVLTree usageTree = new UsageAVLTree();
    static WaterGraph graph = new WaterGraph(20);

    static String[] reservoirs = new String[20];
    static int reservoirCount = 0;

    static Queue<String> leakComplaints = new LinkedList<>();
    static Stack<String> maintenanceHistory = new Stack<>();
    static PriorityQueue<LeakAlert> criticalLeaks =
            new PriorityQueue<>((a, b) -> b.severity - a.severity);

    static int[] regionUsage = new int[20];
    static int regionCount = 0;

    static String[] maintenanceTasks = new String[30];
    static int[] startTime = new int[30];
    static int[] endTime = new int[30];
    static int taskCount = 0;

    static class Pipeline {
        int id;
        String source;
        String destination;
        int capacity;
        int cost;
        String status;

        Pipeline(int id, String source, String destination, int capacity, int cost, String status) {
            this.id = id;
            this.source = source;
            this.destination = destination;
            this.capacity = capacity;
            this.cost = cost;
            this.status = status;
        }
    }

    static class PipelineNode {
        Pipeline data;
        PipelineNode left;
        PipelineNode right;

        PipelineNode(Pipeline data) {
            this.data = data;
        }
    }

    static class PipelineBST {
        PipelineNode root;

        void insert(Pipeline pipeline) {
            root = insertRec(root, pipeline);
        }

        PipelineNode insertRec(PipelineNode root, Pipeline pipeline) {
            if (root == null) {
                return new PipelineNode(pipeline);
            }
            if (pipeline.id < root.data.id) {
                root.left = insertRec(root.left, pipeline);
            } else if (pipeline.id > root.data.id) {
                root.right = insertRec(root.right, pipeline);
            } else {
                System.out.println("Pipeline ID already exists");
            }
            return root;
        }

        Pipeline search(int id) {
            PipelineNode current = root;
            while (current != null) {
                if (id == current.data.id) {
                    return current.data;
                }
                if (id < current.data.id) {
                    current = current.left;
                } else {
                    current = current.right;
                }
            }
            return null;
        }

        void inorder() {
            inorderRec(root);
        }

        void inorderRec(PipelineNode root) {
            if (root != null) {
                inorderRec(root.left);
                System.out.println(root.data.id + " | " + root.data.source + " -> " +
                        root.data.destination + " | Capacity: " + root.data.capacity +
                        " | Cost: " + root.data.cost + " | Status: " + root.data.status);
                inorderRec(root.right);
            }
        }

        void collect(PipelineNode root, List<Pipeline> list) {
            if (root != null) {
                collect(root.left, list);
                list.add(root.data);
                collect(root.right, list);
            }
        }
    }

    static class UsageRecord {
        int regionId;
        String regionName;
        int litres;

        UsageRecord(int regionId, String regionName, int litres) {
            this.regionId = regionId;
            this.regionName = regionName;
            this.litres = litres;
        }
    }

    static class UsageNode {
        UsageRecord data;
        UsageNode left;
        UsageNode right;
        int height;

        UsageNode(UsageRecord data) {
            this.data = data;
            height = 1;
        }
    }

    static class UsageAVLTree {
        UsageNode root;

        int height(UsageNode node) {
            return node == null ? 0 : node.height;
        }

        int balance(UsageNode node) {
            return node == null ? 0 : height(node.left) - height(node.right);
        }

        UsageNode rightRotate(UsageNode y) {
            UsageNode x = y.left;
            UsageNode t = x.right;
            x.right = y;
            y.left = t;
            y.height = Math.max(height(y.left), height(y.right)) + 1;
            x.height = Math.max(height(x.left), height(x.right)) + 1;
            return x;
        }

        UsageNode leftRotate(UsageNode x) {
            UsageNode y = x.right;
            UsageNode t = y.left;
            y.left = x;
            x.right = t;
            x.height = Math.max(height(x.left), height(x.right)) + 1;
            y.height = Math.max(height(y.left), height(y.right)) + 1;
            return y;
        }

        void insert(UsageRecord record) {
            root = insertRec(root, record);
        }

        UsageNode insertRec(UsageNode node, UsageRecord record) {
            if (node == null) {
                return new UsageNode(record);
            }
            if (record.litres < node.data.litres) {
                node.left = insertRec(node.left, record);
            } else {
                node.right = insertRec(node.right, record);
            }

            node.height = 1 + Math.max(height(node.left), height(node.right));
            int bal = balance(node);

            if (bal > 1 && record.litres < node.left.data.litres) {
                return rightRotate(node);
            }
            if (bal < -1 && record.litres >= node.right.data.litres) {
                return leftRotate(node);
            }
            if (bal > 1 && record.litres >= node.left.data.litres) {
                node.left = leftRotate(node.left);
                return rightRotate(node);
            }
            if (bal < -1 && record.litres < node.right.data.litres) {
                node.right = rightRotate(node.right);
                return leftRotate(node);
            }
            return node;
        }

        void displaySorted() {
            displayRec(root);
        }

        void displayRec(UsageNode root) {
            if (root != null) {
                displayRec(root.left);
                System.out.println("Region " + root.data.regionId + " - " +
                        root.data.regionName + " | Usage: " + root.data.litres + " L");
                displayRec(root.right);
            }
        }

        void collect(UsageNode root, List<UsageRecord> list) {
            if (root != null) {
                collect(root.left, list);
                list.add(root.data);
                collect(root.right, list);
            }
        }
    }

    static class Edge {
        int to;
        int cost;

        Edge(int to, int cost) {
            this.to = to;
            this.cost = cost;
        }
    }

    static class WaterGraph {
        int vertices;
        ArrayList<Edge>[] adj;

        @SuppressWarnings("unchecked")
        WaterGraph(int vertices) {
            this.vertices = vertices;
            adj = new ArrayList[vertices];
            for (int i = 0; i < vertices; i++) {
                adj[i] = new ArrayList<>();
            }
        }

        void addConnection(int from, int to, int cost) {
            adj[from].add(new Edge(to, cost));
            adj[to].add(new Edge(from, cost));
        }

        void bfs(int start) {
            boolean[] visited = new boolean[vertices];
            Queue<Integer> q = new LinkedList<>();
            visited[start] = true;
            q.add(start);

            System.out.println("Reachable distribution zones:");
            while (!q.isEmpty()) {
                int current = q.remove();
                System.out.println(current + " - " + getReservoirName(current));
                for (Edge edge : adj[current]) {
                    if (!visited[edge.to]) {
                        visited[edge.to] = true;
                        q.add(edge.to);
                    }
                }
            }
        }

        void dfs(int start) {
            boolean[] visited = new boolean[vertices];
            System.out.println("DFS connectivity path:");
            dfsRec(start, visited);
            System.out.println();
        }

        void dfsRec(int node, boolean[] visited) {
            visited[node] = true;
            System.out.print(node + " ");
            for (Edge edge : adj[node]) {
                if (!visited[edge.to]) {
                    dfsRec(edge.to, visited);
                }
            }
        }

        void dijkstra(int source) {
            int[] dist = new int[vertices];
            boolean[] visited = new boolean[vertices];
            Arrays.fill(dist, 999999);
            dist[source] = 0;

            for (int count = 0; count < vertices - 1; count++) {
                int u = minDistance(dist, visited);
                if (u == -1) {
                    break;
                }
                visited[u] = true;
                for (Edge edge : adj[u]) {
                    if (!visited[edge.to] && dist[u] + edge.cost < dist[edge.to]) {
                        dist[edge.to] = dist[u] + edge.cost;
                    }
                }
            }

            System.out.println("Shortest water distribution costs:");
            for (int i = 0; i < reservoirCount; i++) {
                System.out.println(source + " -> " + i + " = " + dist[i]);
            }
        }

        int minDistance(int[] dist, boolean[] visited) {
            int min = 999999;
            int index = -1;
            for (int i = 0; i < reservoirCount; i++) {
                if (!visited[i] && dist[i] <= min) {
                    min = dist[i];
                    index = i;
                }
            }
            return index;
        }
    }

    static class LeakAlert {
        int pipelineId;
        int severity;
        String location;

        LeakAlert(int pipelineId, int severity, String location) {
            this.pipelineId = pipelineId;
            this.severity = severity;
            this.location = location;
        }
    }

    static String getReservoirName(int index) {
        if (index >= 0 && index < reservoirCount && reservoirs[index] != null) {
            return reservoirs[index];
        }
        return "Unnamed";
    }

    static void login() {
        System.out.println("\n===== WaterGrid Login =====");
        System.out.println("1 Admin Login");
        System.out.println("2 Staff Login");
        System.out.println("3 Public Login");
        System.out.print("Enter choice: ");
        int ch = sc.nextInt();
        sc.nextLine();

        System.out.print("Enter Username: ");
        String user = sc.nextLine();
        System.out.print("Enter Password: ");
        String pass = sc.nextLine();

        if (ch == 1 && user.equals("admin") && pass.equals("1234")) {
            System.out.println("Admin Login Successful");
            mainMenu();
        } else if (ch == 2 && user.equals("staff") && pass.equals("1111")) {
            System.out.println("Staff Login Successful");
            staffMenu();
        } else if (ch == 3 && user.equals("public") && pass.equals("1000")) {
            System.out.println("Public Portal Access");
            publicMenu();
        } else {
            System.out.println("Invalid login");
            login();
        }
    }

    static void mainMenu() {
        while (true) {
            System.out.println("\n===== WaterGrid Smart Water Distribution System =====");
            System.out.println("1 Pipeline Management - BST");
            System.out.println("2 Reservoir Network - Graph BFS DFS Dijkstra");
            System.out.println("3 Water Usage Monitoring - AVL Tree");
            System.out.println("4 Leak Detection Alerts - Priority Queue");
            System.out.println("5 Maintenance Scheduling - Stack and Greedy");
            System.out.println("6 Analytics and Sorting");
            System.out.println("7 Reports");
            System.out.println("8 Exit");
            System.out.print("Enter choice: ");
            int ch = sc.nextInt();

            switch (ch) {
                case 1: pipelineMenu(); break;
                case 2: networkMenu(); break;
                case 3: usageMenu(); break;
                case 4: leakMenu(); break;
                case 5: maintenanceMenu(); break;
                case 6: analyticsMenu(); break;
                case 7: reportMenu(); break;
                case 8: System.exit(0); break;
                default: System.out.println("Invalid choice");
            }
        }
    }

    static void pipelineMenu() {
        while (true) {
            System.out.println("\n--- Pipeline Management using BST ---");
            System.out.println("1 Add Pipeline");
            System.out.println("2 Search Pipeline");
            System.out.println("3 Display Pipelines Sorted");
            System.out.println("4 Back");
            int ch = sc.nextInt();

            switch (ch) {
                case 1: addPipeline(); break;
                case 2: searchPipeline(); break;
                case 3: displayPipelines(); break;
                case 4: return;
                default: System.out.println("Invalid choice");
            }
        }
    }

    static void addPipeline() {
        System.out.print("Enter Pipeline ID: ");
        int id = sc.nextInt();
        sc.nextLine();
        System.out.print("Enter Source: ");
        String source = sc.nextLine();
        System.out.print("Enter Destination: ");
        String destination = sc.nextLine();
        System.out.print("Enter Capacity in litres: ");
        int capacity = sc.nextInt();
        System.out.print("Enter Flow Cost: ");
        int cost = sc.nextInt();
        sc.nextLine();
        System.out.print("Enter Status: ");
        String status = sc.nextLine();

        pipelineTree.insert(new Pipeline(id, source, destination, capacity, cost, status));
        maintenanceHistory.push("Added pipeline " + id);
        System.out.println("Pipeline added successfully");
        exportAllData();
    }

    static void searchPipeline() {
        System.out.print("Enter Pipeline ID: ");
        int id = sc.nextInt();
        Pipeline p = pipelineTree.search(id);
        if (p == null) {
            System.out.println("Pipeline not found");
        } else {
            System.out.println("Found: " + p.id + " | " + p.source + " -> " + p.destination +
                    " | Capacity: " + p.capacity + " | Cost: " + p.cost + " | Status: " + p.status);
        }
    }

    static void displayPipelines() {
        System.out.println("\nPipelines sorted by Pipeline ID:");
        pipelineTree.inorder();
        exportAllData();
    }

    static void networkMenu() {
        while (true) {
            System.out.println("\n--- Reservoir Network Graph ---");
            System.out.println("1 Add Reservoir");
            System.out.println("2 Add Pipeline Connection");
            System.out.println("3 BFS Reachability");
            System.out.println("4 DFS Connectivity");
            System.out.println("5 Dijkstra Shortest Path");
            System.out.println("6 Minimum Cost Network using MST");
            System.out.println("7 All-Zone Connectivity using Floyd Warshall");
            System.out.println("8 Back");
            int ch = sc.nextInt();

            switch (ch) {
                case 1: addReservoir(); break;
                case 2: addConnection(); break;
                case 3: runBfs(); break;
                case 4: runDfs(); break;
                case 5: runDijkstra(); break;
                case 6: runMst(); break;
                case 7: runFloydWarshall(); break;
                case 8: return;
                default: System.out.println("Invalid choice");
            }
        }
    }

    static void addReservoir() {
        if (reservoirCount == reservoirs.length) {
            System.out.println("Reservoir limit reached");
            return;
        }
        sc.nextLine();
        System.out.print("Enter Reservoir or Zone Name: ");
        reservoirs[reservoirCount] = sc.nextLine();
        System.out.println("Reservoir added with index: " + reservoirCount);
        reservoirCount++;
        exportAllData();
    }

    static void addConnection() {
        System.out.print("Enter Source Index: ");
        int from = sc.nextInt();
        System.out.print("Enter Destination Index: ");
        int to = sc.nextInt();
        System.out.print("Enter Flow Cost: ");
        int cost = sc.nextInt();
        if (from >= 0 && from < reservoirCount && to >= 0 && to < reservoirCount) {
            graph.addConnection(from, to, cost);
            System.out.println("Connection added");
            exportAllData();
        } else {
            System.out.println("Invalid reservoir index");
        }
    }

    static void runBfs() {
        System.out.print("Enter Start Index: ");
        int start = sc.nextInt();
        if (start >= 0 && start < reservoirCount) {
            graph.bfs(start);
        } else {
            System.out.println("Invalid index");
        }
    }

    static void runDfs() {
        System.out.print("Enter Start Index: ");
        int start = sc.nextInt();
        if (start >= 0 && start < reservoirCount) {
            graph.dfs(start);
        } else {
            System.out.println("Invalid index");
        }
    }

    static void runDijkstra() {
        System.out.print("Enter Source Index: ");
        int start = sc.nextInt();
        if (start >= 0 && start < reservoirCount) {
            graph.dijkstra(start);
        } else {
            System.out.println("Invalid index");
        }
    }

    static void runMst() {
        if (reservoirCount == 0) {
            System.out.println("No reservoirs added");
            return;
        }

        boolean[] selected = new boolean[reservoirCount];
        selected[0] = true;
        int edgesUsed = 0;
        int totalCost = 0;

        System.out.println("Minimum cost pipeline network using MST:");
        while (edgesUsed < reservoirCount - 1) {
            int minCost = 999999;
            int from = -1;
            int to = -1;

            for (int i = 0; i < reservoirCount; i++) {
                if (selected[i]) {
                    for (Edge edge : graph.adj[i]) {
                        if (!selected[edge.to] && edge.cost < minCost) {
                            minCost = edge.cost;
                            from = i;
                            to = edge.to;
                        }
                    }
                }
            }

            if (to == -1) {
                System.out.println("Network is disconnected. MST cannot include all zones.");
                break;
            }

            selected[to] = true;
            edgesUsed++;
            totalCost += minCost;
            System.out.println(getReservoirName(from) + " -> " + getReservoirName(to) + " | Cost: " + minCost);
        }

        System.out.println("Total minimum network cost: " + totalCost);
    }

    static void runFloydWarshall() {
        int[][] dist = new int[reservoirCount][reservoirCount];
        for (int i = 0; i < reservoirCount; i++) {
            Arrays.fill(dist[i], 999999);
            dist[i][i] = 0;
        }

        for (int i = 0; i < reservoirCount; i++) {
            for (Edge edge : graph.adj[i]) {
                dist[i][edge.to] = Math.min(dist[i][edge.to], edge.cost);
            }
        }

        for (int k = 0; k < reservoirCount; k++) {
            for (int i = 0; i < reservoirCount; i++) {
                for (int j = 0; j < reservoirCount; j++) {
                    if (dist[i][k] + dist[k][j] < dist[i][j]) {
                        dist[i][j] = dist[i][k] + dist[k][j];
                    }
                }
            }
        }

        System.out.println("All-zone shortest connectivity matrix:");
        for (int i = 0; i < reservoirCount; i++) {
            for (int j = 0; j < reservoirCount; j++) {
                if (dist[i][j] == 999999) {
                    System.out.print("INF ");
                } else {
                    System.out.print(dist[i][j] + " ");
                }
            }
            System.out.println();
        }
    }

    static void usageMenu() {
        while (true) {
            System.out.println("\n--- Water Usage Monitoring using AVL Tree ---");
            System.out.println("1 Add Usage Record");
            System.out.println("2 Display Usage Sorted");
            System.out.println("3 Back");
            int ch = sc.nextInt();

            switch (ch) {
                case 1: addUsageRecord(); break;
                case 2: displayUsageRecords(); break;
                case 3: return;
                default: System.out.println("Invalid choice");
            }
        }
    }

    static void addUsageRecord() {
        System.out.print("Enter Region ID: ");
        int id = sc.nextInt();
        sc.nextLine();
        System.out.print("Enter Region Name: ");
        String name = sc.nextLine();
        System.out.print("Enter Water Usage in litres: ");
        int litres = sc.nextInt();
        usageTree.insert(new UsageRecord(id, name, litres));

        if (regionCount < regionUsage.length) {
            regionUsage[regionCount++] = litres;
        }
        System.out.println("Usage record added");
        exportAllData();
    }

    static void displayUsageRecords() {
        System.out.println("\nUsage records sorted by litres:");
        usageTree.displaySorted();
        exportAllData();
    }

    static void leakMenu() {
        while (true) {
            System.out.println("\n--- Leak Detection and Alerts ---");
            System.out.println("1 Register Leak Complaint");
            System.out.println("2 Process Complaint");
            System.out.println("3 Add Critical Leak Alert");
            System.out.println("4 Show Highest Severity Leak");
            System.out.println("5 Display All Complaints");
            System.out.println("6 Back");
            int ch = sc.nextInt();

            switch (ch) {
                case 1: registerLeakComplaint(); break;
                case 2: processLeakComplaint(); break;
                case 3: addCriticalLeak(); break;
                case 4: showCriticalLeak(); break;
                case 5: displayComplaints(); break;
                case 6: return;
                default: System.out.println("Invalid choice");
            }
        }
    }

    static void registerLeakComplaint() {
        sc.nextLine();
        System.out.print("Enter Leak Complaint: ");
        String complaint = sc.nextLine();
        leakComplaints.add(complaint);
        System.out.println("Leak complaint registered");
        exportAllData();
    }

    static void processLeakComplaint() {
        if (leakComplaints.isEmpty()) {
            System.out.println("No complaints");
        } else {
            System.out.println("Processing: " + leakComplaints.remove());
        }
        exportAllData();
    }

    static void addCriticalLeak() {
        System.out.print("Enter Pipeline ID: ");
        int id = sc.nextInt();
        System.out.print("Enter Severity 1-10: ");
        int severity = sc.nextInt();
        sc.nextLine();
        System.out.print("Enter Location: ");
        String location = sc.nextLine();
        criticalLeaks.add(new LeakAlert(id, severity, location));
        System.out.println("Critical leak alert added");
        exportAllData();
    }

    static void showCriticalLeak() {
        if (criticalLeaks.isEmpty()) {
            System.out.println("No critical leaks");
        } else {
            LeakAlert alert = criticalLeaks.peek();
            System.out.println("Highest Priority Leak: Pipeline " + alert.pipelineId +
                    " | Severity: " + alert.severity + " | Location: " + alert.location);
        }
    }

    static void displayComplaints() {
        if (leakComplaints.isEmpty()) {
            System.out.println("No complaints");
            return;
        }
        int i = 1;
        for (String complaint : leakComplaints) {
            System.out.println(i + ". " + complaint);
            i++;
        }
        exportAllData();
    }

    static void maintenanceMenu() {
        while (true) {
            System.out.println("\n--- Maintenance Scheduling ---");
            System.out.println("1 Add Maintenance Task");
            System.out.println("2 Show Greedy Selected Tasks");
            System.out.println("3 Show Maintenance History");
            System.out.println("4 Undo Last Action");
            System.out.println("5 Maintenance Dependency Order using Topological Sort");
            System.out.println("6 Back");
            int ch = sc.nextInt();

            switch (ch) {
                case 1: addMaintenanceTask(); break;
                case 2: selectMaintenanceTasks(); break;
                case 3: showHistory(); break;
                case 4: undoHistory(); break;
                case 5: topologicalMaintenanceOrder(); break;
                case 6: return;
                default: System.out.println("Invalid choice");
            }
        }
    }

    static void addMaintenanceTask() {
        if (taskCount == maintenanceTasks.length) {
            System.out.println("Task limit reached");
            return;
        }
        sc.nextLine();
        System.out.print("Enter Task Name: ");
        maintenanceTasks[taskCount] = sc.nextLine();
        System.out.print("Enter Start Time: ");
        startTime[taskCount] = sc.nextInt();
        System.out.print("Enter End Time: ");
        endTime[taskCount] = sc.nextInt();
        maintenanceHistory.push("Added maintenance task " + maintenanceTasks[taskCount]);
        taskCount++;
        System.out.println("Task added");
        exportAllData();
    }

    static void selectMaintenanceTasks() {
        Integer[] order = new Integer[taskCount];
        for (int i = 0; i < taskCount; i++) {
            order[i] = i;
        }
        Arrays.sort(order, Comparator.comparingInt(i -> endTime[i]));

        int lastEnd = -1;
        System.out.println("Selected non-overlapping maintenance tasks:");
        for (int idx : order) {
            if (startTime[idx] >= lastEnd) {
                System.out.println(maintenanceTasks[idx] + " | " + startTime[idx] + " to " + endTime[idx]);
                lastEnd = endTime[idx];
            }
        }
    }

    static void showHistory() {
        if (maintenanceHistory.isEmpty()) {
            System.out.println("No history");
            return;
        }
        for (String action : maintenanceHistory) {
            System.out.println(action);
        }
    }

    static void undoHistory() {
        if (maintenanceHistory.isEmpty()) {
            System.out.println("No action to undo");
        } else {
            System.out.println("Undo: " + maintenanceHistory.pop());
        }
    }

    static void topologicalMaintenanceOrder() {
        String[] jobs = {
                "Inspect pipeline",
                "Close control valve",
                "Drain affected section",
                "Repair leak",
                "Pressure test",
                "Restore water flow"
        };

        int[][] deps = {
                {0, 1},
                {1, 2},
                {2, 3},
                {3, 4},
                {4, 5}
        };

        int n = jobs.length;
        int[] indegree = new int[n];
        ArrayList<Integer>[] adjList = new ArrayList[n];
        for (int i = 0; i < n; i++) {
            adjList[i] = new ArrayList<>();
        }

        for (int[] dep : deps) {
            adjList[dep[0]].add(dep[1]);
            indegree[dep[1]]++;
        }

        Queue<Integer> q = new LinkedList<>();
        for (int i = 0; i < n; i++) {
            if (indegree[i] == 0) {
                q.add(i);
            }
        }

        System.out.println("Safe maintenance order using Topological Sort:");
        while (!q.isEmpty()) {
            int current = q.remove();
            System.out.println(jobs[current]);
            for (int next : adjList[current]) {
                indegree[next]--;
                if (indegree[next] == 0) {
                    q.add(next);
                }
            }
        }
    }

    static void analyticsMenu() {
        while (true) {
            System.out.println("\n--- Analytics and Sorting ---");
            System.out.println("1 Sort Usage using Merge Sort");
            System.out.println("2 Rank High Consumption using Quick Sort");
            System.out.println("3 Segment Tree Range Sum");
            System.out.println("4 Fenwick Tree Prefix Sum");
            System.out.println("5 Upgrade Selection using 0/1 Knapsack");
            System.out.println("6 Critical Zone Ranking using Heap Sort");
            System.out.println("7 Resource Allocation using Fractional Knapsack");
            System.out.println("8 Demand Trend Analysis using LIS");
            System.out.println("9 Back");
            int ch = sc.nextInt();

            switch (ch) {
                case 1: mergeSortUsage(); break;
                case 2: quickSortUsage(); break;
                case 3: segmentTreeRangeSum(); break;
                case 4: fenwickPrefixSum(); break;
                case 5: zeroOneKnapsack(); break;
                case 6: heapSortCriticalZones(); break;
                case 7: fractionalKnapsack(); break;
                case 8: demandTrendLis(); break;
                case 9: return;
                default: System.out.println("Invalid choice");
            }
        }
    }

    static void mergeSortUsage() {
        int[] arr = Arrays.copyOf(regionUsage, regionCount);
        mergeSort(arr, 0, arr.length - 1);
        System.out.println("Usage sorted using Merge Sort:");
        System.out.println(Arrays.toString(arr));
    }

    static void mergeSort(int[] arr, int left, int right) {
        if (left < right) {
            int mid = (left + right) / 2;
            mergeSort(arr, left, mid);
            mergeSort(arr, mid + 1, right);
            merge(arr, left, mid, right);
        }
    }

    static void merge(int[] arr, int left, int mid, int right) {
        int[] temp = new int[right - left + 1];
        int i = left;
        int j = mid + 1;
        int k = 0;
        while (i <= mid && j <= right) {
            if (arr[i] <= arr[j]) {
                temp[k++] = arr[i++];
            } else {
                temp[k++] = arr[j++];
            }
        }
        while (i <= mid) {
            temp[k++] = arr[i++];
        }
        while (j <= right) {
            temp[k++] = arr[j++];
        }
        for (i = 0; i < temp.length; i++) {
            arr[left + i] = temp[i];
        }
    }

    static void quickSortUsage() {
        int[] arr = Arrays.copyOf(regionUsage, regionCount);
        quickSort(arr, 0, arr.length - 1);
        System.out.println("High consumption ranking using Quick Sort:");
        for (int i = arr.length - 1; i >= 0; i--) {
            System.out.println(arr[i] + " L");
        }
    }

    static void quickSort(int[] arr, int low, int high) {
        if (low < high) {
            int p = partition(arr, low, high);
            quickSort(arr, low, p - 1);
            quickSort(arr, p + 1, high);
        }
    }

    static int partition(int[] arr, int low, int high) {
        int pivot = arr[high];
        int i = low - 1;
        for (int j = low; j < high; j++) {
            if (arr[j] <= pivot) {
                i++;
                int temp = arr[i];
                arr[i] = arr[j];
                arr[j] = temp;
            }
        }
        int temp = arr[i + 1];
        arr[i + 1] = arr[high];
        arr[high] = temp;
        return i + 1;
    }

    static void segmentTreeRangeSum() {
        if (regionCount == 0) {
            System.out.println("No usage records");
            return;
        }
        int[] arr = Arrays.copyOf(regionUsage, regionCount);
        int[] tree = new int[4 * regionCount];
        buildSegmentTree(arr, tree, 0, 0, regionCount - 1);
        System.out.print("Enter left index: ");
        int l = sc.nextInt();
        System.out.print("Enter right index: ");
        int r = sc.nextInt();
        System.out.println("Range consumption = " + querySegment(tree, 0, 0, regionCount - 1, l, r) + " L");
    }

    static void buildSegmentTree(int[] arr, int[] tree, int node, int start, int end) {
        if (start == end) {
            tree[node] = arr[start];
        } else {
            int mid = (start + end) / 2;
            buildSegmentTree(arr, tree, 2 * node + 1, start, mid);
            buildSegmentTree(arr, tree, 2 * node + 2, mid + 1, end);
            tree[node] = tree[2 * node + 1] + tree[2 * node + 2];
        }
    }

    static int querySegment(int[] tree, int node, int start, int end, int l, int r) {
        if (r < start || end < l) {
            return 0;
        }
        if (l <= start && end <= r) {
            return tree[node];
        }
        int mid = (start + end) / 2;
        return querySegment(tree, 2 * node + 1, start, mid, l, r) +
                querySegment(tree, 2 * node + 2, mid + 1, end, l, r);
    }

    static void fenwickPrefixSum() {
        if (regionCount == 0) {
            System.out.println("No usage records");
            return;
        }
        int[] bit = new int[regionCount + 1];
        for (int i = 0; i < regionCount; i++) {
            updateFenwick(bit, i + 1, regionUsage[i]);
        }
        System.out.print("Enter prefix index: ");
        int idx = sc.nextInt();
        System.out.println("Cumulative water usage = " + sumFenwick(bit, idx + 1) + " L");
    }

    static void updateFenwick(int[] bit, int index, int value) {
        while (index < bit.length) {
            bit[index] += value;
            index += index & -index;
        }
    }

    static int sumFenwick(int[] bit, int index) {
        int sum = 0;
        while (index > 0) {
            sum += bit[index];
            index -= index & -index;
        }
        return sum;
    }

    static void zeroOneKnapsack() {
        int[] cost = {10, 20, 30, 40};
        int[] benefit = {60, 100, 120, 160};
        String[] upgrades = {"Sensor Upgrade", "Valve Repair", "Pump Upgrade", "Leak Scanner"};
        System.out.print("Enter available budget: ");
        int budget = sc.nextInt();

        int[][] dp = new int[cost.length + 1][budget + 1];
        for (int i = 1; i <= cost.length; i++) {
            for (int w = 1; w <= budget; w++) {
                if (cost[i - 1] <= w) {
                    dp[i][w] = Math.max(benefit[i - 1] + dp[i - 1][w - cost[i - 1]], dp[i - 1][w]);
                } else {
                    dp[i][w] = dp[i - 1][w];
                }
            }
        }
        System.out.println("Maximum upgrade benefit: " + dp[cost.length][budget]);
        System.out.println("Available upgrades:");
        for (int i = 0; i < upgrades.length; i++) {
            System.out.println(upgrades[i] + " | Cost: " + cost[i] + " | Benefit: " + benefit[i]);
        }
    }

    static void heapSortCriticalZones() {
        if (regionCount == 0) {
            System.out.println("No usage records");
            return;
        }

        int[] arr = Arrays.copyOf(regionUsage, regionCount);
        for (int i = arr.length / 2 - 1; i >= 0; i--) {
            heapify(arr, arr.length, i);
        }

        for (int i = arr.length - 1; i > 0; i--) {
            int temp = arr[0];
            arr[0] = arr[i];
            arr[i] = temp;
            heapify(arr, i, 0);
        }

        System.out.println("Critical supply zones ranked by high consumption using Heap Sort:");
        for (int i = arr.length - 1; i >= 0; i--) {
            System.out.println(arr[i] + " L");
        }
    }

    static void heapify(int[] arr, int size, int root) {
        int largest = root;
        int left = 2 * root + 1;
        int right = 2 * root + 2;

        if (left < size && arr[left] > arr[largest]) {
            largest = left;
        }
        if (right < size && arr[right] > arr[largest]) {
            largest = right;
        }

        if (largest != root) {
            int temp = arr[root];
            arr[root] = arr[largest];
            arr[largest] = temp;
            heapify(arr, size, largest);
        }
    }

    static void fractionalKnapsack() {
        String[] resources = {"Emergency Tanker", "Portable Pump", "Repair Crew", "Leak Sensor Kit"};
        double[] waterBenefit = {80, 70, 60, 45};
        double[] cost = {40, 30, 25, 15};

        System.out.print("Enter resource budget: ");
        double budget = sc.nextDouble();

        Integer[] order = new Integer[resources.length];
        for (int i = 0; i < resources.length; i++) {
            order[i] = i;
        }
        Arrays.sort(order, (a, b) ->
                Double.compare(waterBenefit[b] / cost[b], waterBenefit[a] / cost[a]));

        double totalBenefit = 0;
        System.out.println("Selected water distribution resources using Fractional Knapsack:");
        for (int idx : order) {
            if (budget <= 0) {
                break;
            }

            if (cost[idx] <= budget) {
                budget -= cost[idx];
                totalBenefit += waterBenefit[idx];
                System.out.println(resources[idx] + " | 100%");
            } else {
                double fraction = budget / cost[idx];
                totalBenefit += waterBenefit[idx] * fraction;
                System.out.println(resources[idx] + " | " + (int)(fraction * 100) + "%");
                budget = 0;
            }
        }
        System.out.println("Total distribution benefit: " + totalBenefit);
    }

    static void demandTrendLis() {
        if (regionCount == 0) {
            System.out.println("No usage records");
            return;
        }

        int[] arr = Arrays.copyOf(regionUsage, regionCount);
        int[] lis = new int[arr.length];
        Arrays.fill(lis, 1);

        for (int i = 1; i < arr.length; i++) {
            for (int j = 0; j < i; j++) {
                if (arr[i] > arr[j] && lis[i] < lis[j] + 1) {
                    lis[i] = lis[j] + 1;
                }
            }
        }

        int max = 0;
        for (int value : lis) {
            if (value > max) {
                max = value;
            }
        }

        System.out.println("Longest increasing demand trend length: " + max);
        System.out.println("Usage sequence considered: " + Arrays.toString(arr));
    }

    static void staffMenu() {
        while (true) {
            System.out.println("\n--- Staff Menu ---");
            System.out.println("1 View Pipelines");
            System.out.println("2 View Usage Records");
            System.out.println("3 Process Leak Complaint");
            System.out.println("4 Show Critical Leak");
            System.out.println("5 Logout");
            int ch = sc.nextInt();

            switch (ch) {
                case 1: displayPipelines(); break;
                case 2: displayUsageRecords(); break;
                case 3: processLeakComplaint(); break;
                case 4: showCriticalLeak(); break;
                case 5: return;
                default: System.out.println("Invalid choice");
            }
        }
    }

    static void publicMenu() {
        while (true) {
            System.out.println("\n--- Public Water Issue Portal ---");
            System.out.println("1 Register Leak Complaint");
            System.out.println("2 Exit");
            int ch = sc.nextInt();

            switch (ch) {
                case 1: registerLeakComplaint(); break;
                case 2: return;
                default: System.out.println("Invalid choice");
            }
        }
    }

    static void reportMenu() {
        while (true) {
            System.out.println("\n--- Reports ---");
            System.out.println("1 Export Pipeline Report");
            System.out.println("2 Export Reservoir Report");
            System.out.println("3 Export Leak Report");
            System.out.println("4 Export Maintenance Report");
            System.out.println("5 Efficiency Analysis");
            System.out.println("6 Back");
            int ch = sc.nextInt();

            switch (ch) {
                case 1: exportPipelines(); break;
                case 2: exportReservoirs(); break;
                case 3: exportLeaks(); break;
                case 4: exportMaintenance(); break;
                case 5: efficiencyAnalysis(); break;
                case 6: return;
                default: System.out.println("Invalid choice");
            }
        }
    }

    static void efficiencyAnalysis() {
        System.out.println("Total Reservoirs/Zones: " + reservoirCount);
        System.out.println("Usage Records: " + regionCount);
        System.out.println("Pending Leak Complaints: " + leakComplaints.size());
        System.out.println("Critical Leak Alerts: " + criticalLeaks.size());
        System.out.println("Maintenance Tasks: " + taskCount);
    }

    static void ensureOutFolder() {
        File out = new File("out");
        if (!out.exists()) {
            out.mkdir();
        }
    }

    static void exportPipelines() {
        ensureOutFolder();
        try {
            FileWriter writer = new FileWriter("out/pipelines_report.csv");
            writer.append("PipelineID,Source,Destination,Capacity,Cost,Status\n");
            List<Pipeline> list = new ArrayList<>();
            pipelineTree.collect(pipelineTree.root, list);
            for (Pipeline p : list) {
                writer.append(p.id + "," + p.source + "," + p.destination + "," +
                        p.capacity + "," + p.cost + "," + p.status + "\n");
            }
            writer.close();
            System.out.println("Pipeline report exported");
        } catch (Exception e) {
            System.out.println("Error exporting pipeline report");
        }
    }

    static void exportReservoirs() {
        ensureOutFolder();
        try {
            FileWriter writer = new FileWriter("out/reservoirs_report.csv");
            writer.append("Index,ReservoirName\n");
            for (int i = 0; i < reservoirCount; i++) {
                writer.append(i + "," + reservoirs[i] + "\n");
            }
            writer.close();
            System.out.println("Reservoir report exported");
        } catch (Exception e) {
            System.out.println("Error exporting reservoir report");
        }
    }

    static void exportNetwork() {
        ensureOutFolder();
        try {
            FileWriter writer = new FileWriter("out/network_report.csv");
            writer.append("From,To,Cost\n");
            for (int i = 0; i < reservoirCount; i++) {
                for (Edge edge : graph.adj[i]) {
                    if (i < edge.to) {
                        writer.append(i + "," + edge.to + "," + edge.cost + "\n");
                    }
                }
            }
            writer.close();
        } catch (Exception e) {
            System.out.println("Error exporting network report");
        }
    }

    static void exportUsage() {
        ensureOutFolder();
        try {
            FileWriter writer = new FileWriter("out/usage_report.csv");
            writer.append("RegionNo,UsageInLitres\n");
            for (int i = 0; i < regionCount; i++) {
                writer.append((i + 1) + "," + regionUsage[i] + "\n");
            }
            writer.close();
        } catch (Exception e) {
            System.out.println("Error exporting usage report");
        }
    }

    static void exportComplaints() {
        ensureOutFolder();
        try {
            FileWriter writer = new FileWriter("out/leak_complaints_report.csv");
            writer.append("Complaint\n");
            for (String complaint : leakComplaints) {
                writer.append(complaint + "\n");
            }
            writer.close();
        } catch (Exception e) {
            System.out.println("Error exporting complaints");
        }
    }

    static void exportLeaks() {
        ensureOutFolder();
        try {
            FileWriter writer = new FileWriter("out/critical_leaks_report.csv");
            writer.append("PipelineID,Severity,Location\n");
            for (LeakAlert alert : criticalLeaks) {
                writer.append(alert.pipelineId + "," + alert.severity + "," + alert.location + "\n");
            }
            writer.close();
            System.out.println("Leak report exported");
        } catch (Exception e) {
            System.out.println("Error exporting leaks");
        }
    }

    static void exportMaintenance() {
        ensureOutFolder();
        try {
            FileWriter writer = new FileWriter("out/maintenance_report.csv");
            writer.append("Task,Start,End\n");
            for (int i = 0; i < taskCount; i++) {
                writer.append(maintenanceTasks[i] + "," + startTime[i] + "," + endTime[i] + "\n");
            }
            writer.close();
            System.out.println("Maintenance report exported");
        } catch (Exception e) {
            System.out.println("Error exporting maintenance");
        }
    }

    static void exportAllData() {
        exportWaterGridData();
    }

    static boolean hasDataRows(String fileName) {
        try {
            File file = new File(fileName);
            if (!file.exists()) {
                return false;
            }

            Scanner reader = new Scanner(file);
            if (reader.hasNextLine()) {
                reader.nextLine();
            }
            boolean hasRows = reader.hasNextLine();
            reader.close();
            return hasRows;
        } catch (Exception e) {
            return false;
        }
    }

    static void loadStoredData() {
        if (hasDataRows("out/watergrid_data.csv")) {
            loadWaterGridData();
        } else {
            loadPipelinesFromFile();
            loadReservoirsFromFile();
            loadNetworkFromFile();
            loadUsageFromFile();
            loadComplaintsFromFile();
            loadCriticalLeaksFromFile();
            loadMaintenanceFromFile();
        }
    }

    static boolean storedDataAvailable() {
        return hasDataRows("out/watergrid_data.csv") ||
                hasDataRows("out/pipelines_report.csv") ||
                hasDataRows("out/reservoirs_report.csv") ||
                hasDataRows("out/usage_report.csv") ||
                hasDataRows("out/leak_complaints_report.csv") ||
                hasDataRows("out/critical_leaks_report.csv") ||
                hasDataRows("out/maintenance_report.csv");
    }

    static String safe(String value) {
        if (value == null) {
            return "";
        }
        return value.replace(",", " ");
    }

    static void exportWaterGridData() {
        ensureOutFolder();
        try {
            FileWriter writer = new FileWriter("out/watergrid_data.csv");
            writer.append("WATERGRID PIPELINE DATA\n");
            writer.append("RecordType,PipelineID,Source,Destination,CapacityLitres,FlowCost,Status\n");

            List<Pipeline> pipelines = new ArrayList<>();
            pipelineTree.collect(pipelineTree.root, pipelines);
            for (Pipeline p : pipelines) {
                writer.append("PIPELINE," + p.id + "," + safe(p.source) + "," +
                        safe(p.destination) + "," + p.capacity + "," + p.cost + "," +
                        safe(p.status) + "\n");
            }

            writer.append("\nWATERGRID RESERVOIR AND ZONE DATA\n");
            writer.append("RecordType,ReservoirIndex,ReservoirOrZoneName\n");
            for (int i = 0; i < reservoirCount; i++) {
                writer.append("RESERVOIR," + i + "," + safe(reservoirs[i]) + "\n");
            }

            writer.append("\nWATERGRID NETWORK CONNECTION DATA\n");
            writer.append("RecordType,FromReservoirIndex,ToReservoirIndex,FlowCost\n");
            for (int i = 0; i < reservoirCount; i++) {
                for (Edge edge : graph.adj[i]) {
                    if (i < edge.to) {
                        writer.append("NETWORK," + i + "," + edge.to + "," + edge.cost + "\n");
                    }
                }
            }

            writer.append("\nWATERGRID USAGE DATA\n");
            writer.append("RecordType,RegionID,RegionName,UsageLitres\n");
            List<UsageRecord> usageRecords = new ArrayList<>();
            usageTree.collect(usageTree.root, usageRecords);
            for (UsageRecord record : usageRecords) {
                writer.append("USAGE," + record.regionId + "," + safe(record.regionName) + "," +
                        record.litres + "\n");
            }

            writer.append("\nWATERGRID LEAK COMPLAINT DATA\n");
            writer.append("RecordType,ComplaintText\n");
            for (String complaint : leakComplaints) {
                writer.append("COMPLAINT," + safe(complaint) + "\n");
            }

            writer.append("\nWATERGRID CRITICAL LEAK DATA\n");
            writer.append("RecordType,PipelineID,Severity,Location\n");
            for (LeakAlert alert : criticalLeaks) {
                writer.append("LEAK," + alert.pipelineId + "," + alert.severity + "," +
                        safe(alert.location) + "\n");
            }

            writer.append("\nWATERGRID MAINTENANCE DATA\n");
            writer.append("RecordType,TaskName,StartTime,EndTime\n");
            for (int i = 0; i < taskCount; i++) {
                writer.append("MAINTENANCE," + safe(maintenanceTasks[i]) + "," +
                        startTime[i] + "," + endTime[i] + "\n");
            }

            writer.close();
            System.out.println("WaterGrid data stored in one CSV file");
        } catch (Exception e) {
            System.out.println("Unable to save watergrid_data.csv");
            System.out.println("Close watergrid_data.csv if it is open in Excel, then try again.");
            System.out.println("Reason: " + e.getMessage());
        }
    }

    static void loadWaterGridData() {
        try {
            File file = new File("out/watergrid_data.csv");
            if (!file.exists()) {
                return;
            }

            Scanner reader = new Scanner(file);
            if (reader.hasNextLine()) {
                reader.nextLine();
            }

            while (reader.hasNextLine()) {
                String line = reader.nextLine();
                if (line.trim().isEmpty()) {
                    continue;
                }

                String[] data = line.split(",", -1);
                if (data.length < 2) {
                    continue;
                }

                String type = data[0].trim();
                if (type.equals("PIPELINE") && data.length >= 7) {
                    int id = Integer.parseInt(data[1].trim());
                    String source = data[2].trim();
                    String destination = data[3].trim();
                    int capacity = Integer.parseInt(data[4].trim());
                    int cost = Integer.parseInt(data[5].trim());
                    String status = data[6].trim();
                    pipelineTree.insert(new Pipeline(id, source, destination, capacity, cost, status));
                } else if (type.equals("RESERVOIR") && data.length >= 3) {
                    if (reservoirCount < reservoirs.length) {
                        reservoirs[reservoirCount++] = data[2].trim();
                    }
                } else if (type.equals("NETWORK") && data.length >= 4) {
                    int from = Integer.parseInt(data[1].trim());
                    int to = Integer.parseInt(data[2].trim());
                    int cost = Integer.parseInt(data[3].trim());
                    if (from >= 0 && from < reservoirCount && to >= 0 && to < reservoirCount) {
                        graph.addConnection(from, to, cost);
                    }
                } else if (type.equals("USAGE") && data.length >= 3) {
                    if (regionCount < regionUsage.length) {
                        int regionNo = Integer.parseInt(data[1].trim());
                        String regionName = "Stored-Region-" + regionNo;
                        int litres;

                        if (data.length >= 4) {
                            regionName = data[2].trim();
                            litres = Integer.parseInt(data[3].trim());
                        } else {
                            litres = Integer.parseInt(data[2].trim());
                        }

                        regionUsage[regionCount++] = litres;
                        usageTree.insert(new UsageRecord(regionNo, regionName, litres));
                    }
                } else if (type.equals("COMPLAINT") && data.length >= 2) {
                    if (!data[1].trim().isEmpty()) {
                        leakComplaints.add(data[1].trim());
                    }
                } else if (type.equals("LEAK") && data.length >= 4) {
                    int pipelineId = Integer.parseInt(data[1].trim());
                    int severity = Integer.parseInt(data[2].trim());
                    String location = data[3].trim();
                    criticalLeaks.add(new LeakAlert(pipelineId, severity, location));
                } else if (type.equals("MAINTENANCE") && data.length >= 4) {
                    if (taskCount < maintenanceTasks.length) {
                        maintenanceTasks[taskCount] = data[1].trim();
                        startTime[taskCount] = Integer.parseInt(data[2].trim());
                        endTime[taskCount] = Integer.parseInt(data[3].trim());
                        maintenanceHistory.push("Loaded maintenance task " + maintenanceTasks[taskCount]);
                        taskCount++;
                    }
                }
            }

            reader.close();
        } catch (Exception e) {
            System.out.println("Error loading WaterGrid data");
        }
    }

    static void loadPipelinesFromFile() {
        try {
            File file = new File("out/pipelines_report.csv");
            if (!file.exists()) {
                return;
            }

            Scanner reader = new Scanner(file);
            if (reader.hasNextLine()) {
                reader.nextLine();
            }

            while (reader.hasNextLine()) {
                String line = reader.nextLine();
                if (line.trim().isEmpty()) {
                    continue;
                }

                String[] data = line.split(",");
                if (data.length >= 6) {
                    int id = Integer.parseInt(data[0].trim());
                    String source = data[1].trim();
                    String destination = data[2].trim();
                    int capacity = Integer.parseInt(data[3].trim());
                    int cost = Integer.parseInt(data[4].trim());
                    String status = data[5].trim();
                    pipelineTree.insert(new Pipeline(id, source, destination, capacity, cost, status));
                }
            }
            reader.close();
        } catch (Exception e) {
            System.out.println("Error loading pipeline data");
        }
    }

    static void loadReservoirsFromFile() {
        try {
            File file = new File("out/reservoirs_report.csv");
            if (!file.exists()) {
                return;
            }

            Scanner reader = new Scanner(file);
            if (reader.hasNextLine()) {
                reader.nextLine();
            }

            while (reader.hasNextLine() && reservoirCount < reservoirs.length) {
                String line = reader.nextLine();
                if (line.trim().isEmpty()) {
                    continue;
                }

                String[] data = line.split(",");
                if (data.length >= 2) {
                    reservoirs[reservoirCount++] = data[1].trim();
                }
            }
            reader.close();
        } catch (Exception e) {
            System.out.println("Error loading reservoir data");
        }
    }

    static void loadNetworkFromFile() {
        try {
            File file = new File("out/network_report.csv");
            if (!file.exists()) {
                return;
            }

            Scanner reader = new Scanner(file);
            if (reader.hasNextLine()) {
                reader.nextLine();
            }

            while (reader.hasNextLine()) {
                String line = reader.nextLine();
                if (line.trim().isEmpty()) {
                    continue;
                }

                String[] data = line.split(",");
                if (data.length >= 3) {
                    int from = Integer.parseInt(data[0].trim());
                    int to = Integer.parseInt(data[1].trim());
                    int cost = Integer.parseInt(data[2].trim());
                    if (from >= 0 && from < reservoirCount && to >= 0 && to < reservoirCount) {
                        graph.addConnection(from, to, cost);
                    }
                }
            }
            reader.close();
        } catch (Exception e) {
            System.out.println("Error loading network data");
        }
    }

    static void loadUsageFromFile() {
        try {
            File file = new File("out/usage_report.csv");
            if (!file.exists()) {
                return;
            }

            Scanner reader = new Scanner(file);
            if (reader.hasNextLine()) {
                reader.nextLine();
            }

            int regionNo = 1;
            while (reader.hasNextLine() && regionCount < regionUsage.length) {
                String line = reader.nextLine();
                if (line.trim().isEmpty()) {
                    continue;
                }

                String[] data = line.split(",");
                int litres;
                if (data.length == 1) {
                    litres = Integer.parseInt(data[0].trim());
                } else {
                    litres = Integer.parseInt(data[1].trim());
                }

                regionUsage[regionCount++] = litres;
                usageTree.insert(new UsageRecord(regionNo, "Stored-Region-" + regionNo, litres));
                regionNo++;
            }
            reader.close();
        } catch (Exception e) {
            System.out.println("Error loading usage data");
        }
    }

    static void loadComplaintsFromFile() {
        try {
            File file = new File("out/leak_complaints_report.csv");
            if (!file.exists()) {
                return;
            }

            Scanner reader = new Scanner(file);
            if (reader.hasNextLine()) {
                reader.nextLine();
            }

            while (reader.hasNextLine()) {
                String line = reader.nextLine();
                if (!line.trim().isEmpty()) {
                    leakComplaints.add(line.trim());
                }
            }
            reader.close();
        } catch (Exception e) {
            System.out.println("Error loading complaints");
        }
    }

    static void loadCriticalLeaksFromFile() {
        try {
            File file = new File("out/critical_leaks_report.csv");
            if (!file.exists()) {
                return;
            }

            Scanner reader = new Scanner(file);
            if (reader.hasNextLine()) {
                reader.nextLine();
            }

            while (reader.hasNextLine()) {
                String line = reader.nextLine();
                if (line.trim().isEmpty()) {
                    continue;
                }

                String[] data = line.split(",");
                if (data.length >= 3) {
                    int pipelineId = Integer.parseInt(data[0].trim());
                    int severity = Integer.parseInt(data[1].trim());
                    String location = data[2].trim();
                    criticalLeaks.add(new LeakAlert(pipelineId, severity, location));
                }
            }
            reader.close();
        } catch (Exception e) {
            System.out.println("Error loading critical leaks");
        }
    }

    static void loadMaintenanceFromFile() {
        try {
            File file = new File("out/maintenance_report.csv");
            if (!file.exists()) {
                return;
            }

            Scanner reader = new Scanner(file);
            if (reader.hasNextLine()) {
                reader.nextLine();
            }

            while (reader.hasNextLine() && taskCount < maintenanceTasks.length) {
                String line = reader.nextLine();
                if (line.trim().isEmpty()) {
                    continue;
                }

                String[] data = line.split(",");
                if (data.length >= 3) {
                    maintenanceTasks[taskCount] = data[0].trim();
                    startTime[taskCount] = Integer.parseInt(data[1].trim());
                    endTime[taskCount] = Integer.parseInt(data[2].trim());
                    maintenanceHistory.push("Loaded maintenance task " + maintenanceTasks[taskCount]);
                    taskCount++;
                }
            }
            reader.close();
        } catch (Exception e) {
            System.out.println("Error loading maintenance data");
        }
    }

    static void loadSampleData() {
        pipelineTree.insert(new Pipeline(101, "Reservoir-A", "Zone-1", 5000, 4, "Active"));
        pipelineTree.insert(new Pipeline(103, "Reservoir-B", "Zone-3", 3500, 7, "Active"));
        pipelineTree.insert(new Pipeline(102, "Reservoir-A", "Zone-2", 4200, 5, "Maintenance"));

        reservoirs[reservoirCount++] = "Reservoir-A";
        reservoirs[reservoirCount++] = "Zone-1";
        reservoirs[reservoirCount++] = "Zone-2";
        reservoirs[reservoirCount++] = "Reservoir-B";
        reservoirs[reservoirCount++] = "Zone-3";

        graph.addConnection(0, 1, 4);
        graph.addConnection(0, 2, 5);
        graph.addConnection(3, 4, 7);
        graph.addConnection(2, 4, 6);

        usageTree.insert(new UsageRecord(1, "Zone-1", 3200));
        usageTree.insert(new UsageRecord(2, "Zone-2", 4100));
        usageTree.insert(new UsageRecord(3, "Zone-3", 2900));
        regionUsage[regionCount++] = 3200;
        regionUsage[regionCount++] = 4100;
        regionUsage[regionCount++] = 2900;

        criticalLeaks.add(new LeakAlert(102, 8, "Zone-2 junction"));
        leakComplaints.add("Low pressure near Zone-1");
    }

    public static void main(String[] args) {
        ensureOutFolder();
        if (storedDataAvailable()) {
            loadStoredData();
            exportAllData();
            System.out.println("Stored WaterGrid data loaded successfully");
        } else {
            loadSampleData();
            exportAllData();
        }
        login();
    }
}
